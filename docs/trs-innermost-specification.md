---
type: Formal Specification
title: "TRS Innermost: specification and semantic correspondence"
status: draft
---
# TRS Innermost

The definition-only package is separate from [derived properties](../thys/Category_Properties/TRS_Innermost_Properties.thy)
and examples. See the [current package guide](category-specifications.md) for the three-layer layout.

Read [TRS_Innermost_Spec](../thys/Category_Specifications/TRS_Innermost_Spec.thy),
[examples](../thys/Category_Properties/TRS_Innermost_Examples.thy),
[equivalence](../thys/Category_Bridges/Bridge/TRS_Innermost_Equivalence.thy),
and the [checker bridge](../thys/Category_Bridges/Bridge/TRS_Innermost_Checker_Bridge.thy).

A step contracts a rule instance in an arbitrary context, provided every proper
subterm of that instance is irreducible. Irreducibility means no instance of any
left side occurs anywhere in the term. Other branches may contain redexes;
there is no left-to-right strategy. Terms and substitutions can be nonground.

`innermost_normal R t`, `innermost_step R s t` and
`trs_innermost_terminates R` have no arity parameter or signature-correctness
guards. Termination is absence of an infinite sequence of innermost steps over
all finite first-order terms. Its negation is exposed by
`trs_innermost_nontermination_iff`.

Input validity remains separate: `trs_problem A R` requires finitely many rules
with signature-correct sides. Variable left sides and extra right-side variables
are allowed. Validity does not restrict the terms on which innermost rewriting
is defined. The examples prove that a valid variable rule can contract a
malformed term, and that an extra right-side variable can produce a malformed
target from a correct source. The former unconditional endpoint-correctness
claim therefore no longer applies. The decreasing-rule and below-root examples
continue to hold without arity assumptions.

## Correspondence statements

- `normal_iff`: irreducibility iff the translated term belongs to
  `NF_terms (lhss (to_rules R))`.
- `normal_subterms_iff`: the canonical proper-subterm normality test iff the
  native proper-subterm normality test.
- `innermost_step_iff`: the canonical step iff the translated pair belongs to
  `irstep False (to_rules R)`.
- `trs_innermost_terminates_iff`: the canonical property iff
  `SN (irstep False (to_rules R))`.
- `trs_innermost_nonterminates_iff`: the negated equivalence.

These equivalences hold for arbitrary symbol and variable types, with no
signature, finiteness, countability or infinite-variable assumptions. Direct
structural translation replaces the former signature-extension argument and
its term-to-variable injection. No signature-restricted termination predicate
is inserted into the specification.

`trs_innermost_checker_YES` and `trs_innermost_checker_NO` conclude the canonical
property and its negation respectively. Both assume `tp_spec I`, `dpp_spec J`,
`tp_ops.nfs I tp = False`, `set (tp_ops.Q I tp) = lhss (to_rules R)`,
`set (tp_ops.R I tp) = to_rules R`, and `tp_ops.Rw I tp = []`.
The native checker API requires symbol classes `countable`, `compare_order`
and `showl`; variables are strings. This API constraint is separate from the
unrestricted mathematical equivalence. Acceptance is respectively
`isOK (check_trs_termination_proof I J False i tp prf)` or
`isOK (check_trs_nontermination_proof I J False i tp prf)`.
The mathematical connection no longer needs a `trs_problem` premise.

The `False` certificate argument forbids assumptions. The `nfs = False` field
is the default Innermost configuration: proper redex subterms must be normal,
but the checker does not impose a separate normality restriction on all
substitution images. See the [package page](category-specifications.md) for
build status and the boundary of the claims.

## Strict concrete bridge

The [completed concrete review](trs-innermost-trust-boundary.md) composes the
integrated checker with this specification. Its YES/NO corollaries discharge
the abstract module contracts above. Bound runtime paths require explicit
`nfs=false`, no weak rules and exact original-input correspondence; omitted or
true flags are rejected. See that review for exact premises and remaining trust.
