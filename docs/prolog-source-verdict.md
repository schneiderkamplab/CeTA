---
type: Verification report
title: "Prolog source-binding verdict"
status: stable
---
# Prolog source-binding verdict

A supported static Prolog CPF6 certificate whose source program or query differs
from its embedded cut child returns **REJECTED (exit 1)**. It previously returned
UNSUPPORTED. Clause order, cut goals, query predicate and modes participate in the
same structural equality check.

`Ceta.Input.Cpf6` now distinguishes unsupported decoding from failed semantic
binding using a typed error. The category adapter maps that error directly to the
shared verdict. It neither matches diagnostic strings nor tries another checker.
Generated Isabelle checking logic, accepted CLI options and mathematical criteria
are unchanged.

The companion LeTA change uses its existing typed decode error. Reproduction and
cross-checker mutation evidence are recorded in the sibling
[Prolog audit](https://github.com/schneiderkamplab/LeTA/blob/main/docs/ferrum-prolog-audit.md).

Validation passes: eight targeted cases per checker, 156 shared CLI checks, and
479 LP/cut preservation certificates per checker. CeTA also accepts all 204 Prolog
census certificates. The built executable SHA-256 is
`27203658acfcf69befa9c26256861e81437c84ee8e0eb0d886a0fb5aef9ec542`.

The integer-recurrence regression also validates every nested CPF envelope in
source-form evidence against the public CPF 3.0/4.0/5.0/6.0 version set. This
prevents historical numeric parsers from accepting arbitrary version strings.
A source-form answer mismatch is a REJECTED semantic obligation. The adapter
preserves the declared child version and does not change generated checking logic.

The corrected child-version guard validates one `cpfVersion` directly, allowing
native lookup tables; the child category parser checks the remaining structure.
Positive controls caught an initial attempt that incorrectly required empty tables.
The final binary SHA-256 is
`822e705f1a02b7101a053fb721307726a2b6b23f699cf52d941efdf5538ceaf9`.
It passes the paired 44 recurrence cases and 156 shared CLI checks, accepts all
204 Prolog and 479 LP/cut preservation certificates, and certifies both fresh
replay outputs twice. The [LeTA recurrence report](https://github.com/schneiderkamplab/LeTA/blob/main/docs/ferrum-prolog-integer-recurrence.md)
publishes the compressed receipts and hashes, including failed development checks.
