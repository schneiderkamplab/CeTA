"""Generate an Isabelle session that replays the archived Prolog call traces."""
import argparse
import json
from pathlib import Path

from prepare_binary64_public_replay import project_documents


def prepare(evidence, output):
    receipt = json.loads((evidence / "public-prefix-replay.json").read_text())
    paths, checks = project_documents(evidence, output, receipt, 20, "projected_xml_sha256")
    session = "Call_Trace_Archive_Nontermination"
    theory = [
        f"theory {session}",
        '  imports "Category_Prolog_Call_Trace_Bridge.Prolog_Call_Trace_Public_Checker"',
        '    "Category_LP_Library.LP_Prolog_List_Observation_Code"',
        "begin",
        "definition replay_nontermination where",
        '  "replay_nontermination xml q modes = (case prolog_call_trace_public_query (String.explode xml) of',
        r'    None \<Rightarrow> False | Some (_,p,ms) \<Rightarrow> p = String.explode q \<and> ms = modes)"',
        r"ML \<open>",
        "val verdicts = [@{thm prolog_call_trace_public_nontermination}, @{thm prolog_call_trace_verdict}];",
        "val _ = if Thm_Deps.has_skip_proof verdicts orelse not (null (Thm_Deps.all_oracles verdicts))",
        '  then error "Untrusted public nontermination theorem" else ();',
        r"\<close>",
        'code_reserved (SML) "before"',
        "code_reflect Call_Nontermination functions replay_nontermination",
        *(f'external_file "{path.name}.xml"' for path in paths),
        r"ML \<open>",
        "local",
        "  fun check key q modes =",
        '    let val file = key ^ ".xml"',
        "        val xml = File.read (Path.append (Resources.master_directory @{theory}) (Path.basic file))",
        "    in if Call_Nontermination.replay_nontermination xml q modes then",
        '      Export.export @{theory} (Path.binding0 (Path.make ["nontermination", file]))',
        r'        [XML.Text (q ^ "\n" ^ commas (map Bool.toString modes))]',
        '    else error ("Rejected public call trace " ^ key) end',
        "in", *checks, "end", r"\<close>", "end",
    ]
    (output / (session + ".thy")).write_text("\n".join(theory) + "\n")
    (output / "ROOT").write_text(f"session {session} = Category_Prolog_Call_Trace_Bridge +\n"
                                 f"  options [quick_and_dirty = false]\n  theories {session}\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("evidence", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    prepare(args.evidence, args.output)
