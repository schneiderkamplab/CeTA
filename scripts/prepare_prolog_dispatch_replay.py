"""Generate an Isabelle replay session for archived Prolog dispatch proofs from original CPF documents."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile
import xml.etree.ElementTree as ET

from prepare_binary64_public_replay import build_projector, digest


THEORY = r'''theory SESSION
  imports "PARENT.CHECKER"
begin
definition replay where
  "replay XML_ARGS n query modes = (case QUERY_FUNCTION PARSER_ARGS of
    Some (P,q,ms) \<Rightarrow> length P = length (n :: bool list) \<and> q = String.explode query \<and> modes = ms | None \<Rightarrow> False)"
NEGATIVE_DEFINITION
ML \<open>
val verdicts = [@{thm VERDICT}];
val _ = if Thm_Deps.has_skip_proof verdicts then error "Admitted verdict" else ();
val dependencies = Thm_Deps.all_oracles verdicts |> map (fn ((name,_),_) => name) |> sort_distinct string_ord;
CHECK_DEPENDENCIES
val _ = Export.export @{theory} (Path.binding0 (Path.make ["trust","oracles"])) [XML.Text (cat_lines dependencies)];
\<close>
code_reserved (SML) "before"
code_reflect Dispatch_Replay functions replay NEGATIVE_FUNCTION
FILES
ML \<open>
local
  fun read file = File.read (Path.append (Resources.master_directory @{theory}) (Path.basic file))
  fun check key n q ms =
    if Dispatch_Replay.replay READ_ARGS (replicate n true) q ms then
      Export.export @{theory} (Path.binding0 (Path.make ["VERDICT_KIND",key]))
        [XML.Text (q ^ "\n" ^ commas (map Bool.toString ms))]
    else error ("Rejected Prolog certificate " ^ key)
NEGATIVE_HELPER
in
CHECKS
end
\<close>
end
'''


def prepare(family, documents, output):
    label, parent, tag, arguments, verdict_kind = {
        "undefined": ("Undefined", "Category_Prolog_Binary64_Bridge", "prologUndefinedQueryProof",
                      ["program_xml", "cert"], "termination"),
        "uniform": ("Uniform", "Category_Prolog_Uniform_Bridge", "prologStaticUniformRecursionProof",
                    ["cert"], "nontermination"),
        "static": ("Static_SEG", "Category_Prolog_Static_SEG_Bridge", "prologStaticSEGProof",
                   ["cert", "child"], "termination"),
    }[family]
    session = label + "_Archive_Replay"
    output.mkdir(parents=True, exist_ok=True)
    files, checks, mutations = [], [], []
    with tempfile.TemporaryDirectory() as work:
        tmp = Path(work)
        projector = build_projector(Path(__file__).resolve().parents[1], tmp)
        originals = {}
        for document in documents:
            raw = document.read_bytes()
            key = digest(raw)
            if key in originals:
                raise ValueError(f"duplicate CPF {key}")
            originals[key] = raw
            (tmp / key).write_bytes(raw)
        subprocess.run([projector, *(tmp / key for key in originals)], check=True)
        for key, raw in sorted(originals.items()):
            doc = ET.fromstring(raw)
            if doc.find("./proof/" + tag) is None:
                raise ValueError(f"{key} does not contain {tag}")
            program = doc.find("./input/prologInput/program")
            query = doc.find("./input/prologInput/query")
            predicate = query.findtext("predicate")
            if not re.fullmatch(r"[a-zA-Z0-9:_]+", predicate):
                raise ValueError(f"unexpected predicate encoding in {key}")
            modes = [{"false": "false", "true": "true"}[mode.text] for mode in query.findall("modes/mode")]
            if "program_xml" in arguments:
                (output / (key + ".source")).write_bytes(ET.tostring(program))
                files.append(f'external_file "{key}.source"')
                if len(program):
                    incomplete = ET.fromstring(ET.tostring(program))
                    incomplete.remove(incomplete[0])
                    (output / (key + ".incomplete")).write_bytes(ET.tostring(incomplete))
                    files.append(f'external_file "{key}.incomplete"')
                    mutations.append((key, "program_xml"))
            native = (tmp / (key + ".native")).read_bytes()
            if "child" in arguments:
                child = ET.fromstring(native).find("./lpCutSEGDependencyTriplesProof")
                if child is None:
                    raise ValueError(f"missing dependency-triples child in {key}")
                (output / (key + ".child")).write_bytes(ET.tostring(child))
                files.append(f'external_file "{key}.child"')
            if family in {"uniform", "static"}:
                changed_arg = "cert" if family == "uniform" else "child"
                altered = ET.fromstring(native if family == "uniform" else ET.tostring(child))
                if family == "uniform":
                    witness = altered.find("./lpCutUniformRecursionProof/clause")
                    witness.text = str(len(program.findall("clause")))
                else:
                    mode = altered.find("./modes/mode")
                    mode.text = {"true": "false", "false": "true"}[mode.text]
                (output / (key + ".incomplete")).write_bytes(ET.tostring(altered))
                files.append(f'external_file "{key}.incomplete"')
                mutations.append((key, changed_arg))
            (output / (key + ".xml")).write_bytes(native)
            files.append(f'external_file "{key}.xml"')
            checks.append(f'  val _ = check "{key}" {len(program.findall("clause"))} '
                          f'{json.dumps(predicate)} [{",".join(modes)}];')
    suffixes = [{"cert": "xml", "program_xml": "source"}.get(arg, arg) for arg in arguments]
    replacements = {
        "CHECK_DEPENDENCIES": (
            r'''val inherited = Thm_Deps.all_oracles [@{thm lp_cut_seg_triples_rational_yes}]
  |> map (fn ((name,_),_) => name) |> sort_distinct string_ord;
val allowed = ["Regexp_Method.check_eqv","Types_To_Sets.cancel_type_definition"];
val _ = if dependencies = inherited andalso subset (op =) (dependencies,allowed) then ()
  else error ("Unexpected static verdict dependencies: " ^ commas dependencies);'''
            if family == "static" else
            'val _ = if null dependencies then () else error ("Unexpected verdict dependencies: " ^ commas dependencies);'),
        "SESSION": session, "PARENT": parent, "CHECKER": f"Prolog_{label}_Public_Checker",
        "QUERY_FUNCTION": f"prolog_{family}_public_query", "VERDICT_KIND": verdict_kind,
        "VERDICT": f"prolog_{family}_public_verdict",
        "XML_ARGS": " ".join(arguments),
        "PARSER_ARGS": " ".join(f"(String.explode {arg})" for arg in arguments),
        "READ_ARGS": ' '.join(f'(read (key ^ ".{suffix}"))' for suffix in suffixes),
        "NEGATIVE_DEFINITION": (
            "definition rejects where\n  \"rejects " + " ".join(arguments) + " = (case "
            + f"prolog_{family}_public_query " + " ".join(f"(String.explode {a})" for a in arguments)
            + r' of None \<Rightarrow> True | Some _ \<Rightarrow> False)"' if mutations else ""),
        "NEGATIVE_FUNCTION": "rejects" if mutations else "",
        "NEGATIVE_HELPER": "",
        "FILES": "\n".join(files),
        "CHECKS": "\n".join(checks + [
            "  val _ = if Dispatch_Replay.rejects " + " ".join(
                f'(read "{key}.{suffix if arg != changed else 'incomplete'}")'
                for arg, suffix in zip(arguments, suffixes, strict=True))
            + f' then () else error "Accepted altered {changed}: {key}";'
            for key, changed in mutations]),
    }
    theory = THEORY
    for marker, value in replacements.items():
        theory = theory.replace(marker, value)
    (output / (session + ".thy")).write_text(theory)
    (output / "ROOT").write_text(f"session {session} = {parent} +\n"
                                 f"  options [quick_and_dirty = false]\n  theories {session}\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", choices=["undefined", "uniform", "static"])
    parser.add_argument("output", type=Path)
    parser.add_argument("documents", type=Path, nargs="+")
    args = parser.parse_args()
    prepare(args.family, args.documents, args.output)
