---
type: Verification report
title: "Stopped Prolog table bounds"
status: stable
---
# Stopped Prolog table bounds

The stopped guarded-region checker now validates the return-state, free-variable
and context table lengths before reading their root entries. The old order
could evaluate partial list indexing before the later control checker rejected
the malformed table. Twelve genuine-certificate mutations exposed this crash.
The repair belongs to `LP_Prolog_Stopped_Guarded_Region.thy`; no exception handler
or rejection fallback is added to the CLI.

## Verification

The changed theory and its dependent stopped XML soundness theorem passed
Isabelle checking and the dependency audit. Haskell is regenerated from the
checked theory. The first export exposed a stale recipe omitting the existing
finite-local and finite-direct entry points; its artifacts are preserved under
`target/prolog-stopped-table-20261203/attempt-incomplete-export` and are not
release evidence. The corrected recipe retains both entry points. A second export exposed import
priority selecting an atom-only static-template equation. The recipe now
explicitly selects the existing complete equation from
`LP_Prolog_Finite_Local_Invariant`; no generated code is edited. Its checked
parent checkpoint and both superseded export attempts are retained.

The full export/build and regression gate pass. All 169 earlier focused cases
pass twice, including the 12 former crashes, and six genuine certificates pass
twice: 350 checks, zero failures. The standalone regression script passes all
28 checks and reproduces all 12 crashes twice on the previous binary.
All 10,770 paired semantic checks, 156 CLI checks, two passes of all 204 expanded
Prolog certificates and 479 LP/cut certificates pass. Malformed tables return
exactly `REJECTED` and exit code 1. No CLI options, verdict vocabulary or supported
CPF versions change. The full historical CPF population is not rerun here.

Final binary SHA-256:
`354650ae1f283c180481a64258885b0cb8d50e049f05b351b9de2e69ad4d0acf`.
Only `Prolog_Stable_Mixed_Generated.hs` changes in the verified snapshot; its
final code diff contains only the table-length guards. The complete static
helper and all 11 public Prolog entry points are preserved.

## Reproduction

Use the ferrum conda environment. The verification command is
`scripts/verify_prolog_recurrent_simulation.py --export-stopped-mixed`, executed
through `isabelle env` with the recorded checked parent heap. The build uses
`scripts/build_unified_checker.py --jobs 4` and verified snapshots for unchanged
categories. Exact commands, logs and hashes are staged in
`target/prolog-stopped-table-20261203` and the paired LeTA gate.
Generated snapshot compression uses `pigz -p 16`; evidence compression uses
16 XZ threads. The [summary](data/prolog-stopped-tables-20261203/summary.json),
[evidence](data/prolog-stopped-tables-20261203/evidence.tar.xz) and
[member hashes](data/prolog-stopped-tables-20261203/hashes.json) record the gate.
