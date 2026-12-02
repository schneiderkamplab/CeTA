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
