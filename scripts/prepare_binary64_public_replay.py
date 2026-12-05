"""Build an Isabelle replay session from the frozen Binary64 campaign evidence."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile
import xml.etree.ElementTree as ET
import zipfile


def digest(data):
    return hashlib.sha256(data).hexdigest()


def build_projector(ceta, tmp):
    helper = tmp / "Project.hs"
    helper.write_text("""import Ceta.Input.Cpf6 (prologCertificate)
import System.Environment (getArgs)
main = getArgs >>= mapM_ project
project path = do
  cpf <- readFile path
  either (fail . show) (writeFile (path ++ ".native")) (prologCertificate cpf)
""")
    subprocess.run(["ghc", "-v0", "-i" + str(ceta / "src/Haskell"),
                    "-outputdir", str(tmp), "-o", str(tmp / "project"), str(helper)], check=True)
    return tmp / "project"


def project_documents(evidence, output, receipt, count, projection_hash):
    archive = evidence / "evidence.zip"
    if digest(archive.read_bytes()) != receipt["archive_sha256"]:
        raise ValueError("archive digest mismatch")
    documents = receipt["documents"]
    if len(documents) != count or len({d["certificate"] for d in documents}) != count:
        raise ValueError(f"expected {count} distinct archived documents")
    ceta = Path(__file__).resolve().parents[1]
    output.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as work, zipfile.ZipFile(archive) as source:
        tmp = Path(work)
        projector = build_projector(ceta, tmp)
        checks = []
        paths = []
        for doc in documents:
            key = doc["certificate"]
            if not re.fullmatch("[0-9a-f]{64}", key):
                raise ValueError("invalid digest")
            cpf = source.read("retained/" + key + ".xml")
            if digest(cpf) != key:
                raise ValueError("CPF digest mismatch: " + key)
            path = tmp / key
            path.write_bytes(cpf)
            paths.append(path)
            query = ET.fromstring(cpf).find(".//prologInput/query")
            predicate = query.findtext("predicate")
            if not re.fullmatch(r"[a-zA-Z0-9:_]+", predicate):
                raise ValueError("unexpected predicate encoding: " + key)
            modes = [{"true": "true", "false": "false"}[m.text] for m in query.findall("modes/mode")]
            checks.append(f'  val _ = check "{key}" "{predicate}" [{", ".join(modes)}];')
        subprocess.run([str(projector), *paths], check=True)
        for doc, path in zip(documents, paths, strict=True):
            projected = path.with_suffix(".native").read_bytes()
            if digest(projected) != doc[projection_hash]:
                raise ValueError("projected XML digest mismatch: " + path.name)
            (output / (path.name + ".xml")).write_bytes(projected)
    return paths, checks


def prepare(evidence, output):
    receipt = json.loads((evidence / "public-bridge-replay.json").read_text())
    paths, checks = project_documents(evidence, output, receipt, 24, "ceta_projected_xml_sha256")
    theory = ['theory Binary64_Archive_Replay',
              '  imports "Category_Prolog_Binary64_Bridge.Prolog_Binary64_Public_Checker"',
              '    "Category_LP_Library.LP_Prolog_List_Observation_Code"', 'begin',
              'definition replay_query where',
              '  "replay_query xml q modes = (case prolog_public_claim (String.explode xml) of',
              '    None ⇒ False | Some (_,p,ms) ⇒ p = String.explode q ∧ ms = modes)"',
              'code_reserved (SML) "before"',
              'code_reflect Binary64_Replay functions replay_query']
    theory.extend(f'external_file "{path.name}.xml"' for path in paths)
    theory.extend(['ML ‹', 'local',
                   '  fun check key predicate modes =',
                   '    let val xml = File.read (Path.append (Resources.master_directory @{theory}) (Path.basic (key ^ ".xml")))',
                   '    in if Binary64_Replay.replay_query xml predicate modes then',
                   '      Export.export @{theory} (Path.binding0 (Path.make ["verified", key]))',
                   '        [XML.Text (predicate ^ "\\n" ^ commas (map Bool.toString modes) ^ "\\n")]',
                   '    else error ("Rejected public Binary64 query " ^ key) end',
                   'in', *checks, 'end', '›', 'end'])
    replacements = {'⇒':r'\<Rightarrow>', '∧':r'\<and>', '‹':r'\<open>', '›':r'\<close>'}
    contents = "\n".join(theory) + "\n"
    for char, escape in replacements.items():
        contents = contents.replace(char, escape)
    (output / "Binary64_Archive_Replay.thy").write_text(contents)
    (output / "ROOT").write_text("session Binary64_Archive_Replay = Category_Prolog_Binary64_Bridge +\n"
                                 "  options [quick_and_dirty = false]\n  theories Binary64_Archive_Replay\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("evidence", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    prepare(args.evidence, args.output)
