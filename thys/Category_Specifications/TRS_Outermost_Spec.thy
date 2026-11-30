theory TRS_Outermost_Spec
  imports TRS_Spec_Base Rewriting_Sequences_Spec
begin
text \<open>Outermost rewriting uses finite first-order terms, arbitrary
substitutions and one-hole contexts. There is no left-linearity condition,
variable-left-side prohibition, or right-variable restriction. Input validity
is described separately by trs_problem.\<close>
definition outermost_root_redex :: "('f,'v) rewriting_rules \<Rightarrow>
  ('f,'v) fo_term \<Rightarrow> bool" where
  "outermost_root_redex R t \<longleftrightarrow>
    (\<exists>l r sigma. (l,r) \<in> R \<and>
      t = fo_subst sigma l)"

text \<open>Every node strictly above the selected hole must fail to match a
rule left side. The hole itself may be a redex, as may other branches.
This imposes neither a left-to-right order nor a fairness condition.\<close>
fun outermost_above ::
  "('f,'v) rewriting_rules \<Rightarrow> ('f, 'v) fo_context \<Rightarrow> ('f,
    'v) fo_term \<Rightarrow> bool" where
  "outermost_above R SHole u = True"
| "outermost_above R (SMore f ls C rs) u =
    (\<not> outermost_root_redex R (fo_plug (SMore f ls C rs) u) \<and>
      outermost_above R C u)"
definition outermost_step ::
  "('f,'v) rewriting_rules \<Rightarrow> ('f, 'v) fo_term \<Rightarrow> ('f, 'v)
    fo_term \<Rightarrow> bool" where
  "outermost_step R s t \<longleftrightarrow>
    (\<exists>l r C sigma. (l,r) \<in> R \<and> outermost_above R C (fo_subst sigma l) \<and>
      s = fo_plug C (fo_subst sigma l) \<and>
      t = fo_plug C (fo_subst sigma r))"
text \<open>Termination means that every outermost sequence on arbitrary
finite first-order terms is finite, including open terms. Input validity
remains separate from this termination property.\<close>
definition trs_outermost_terminates ::
  "('f,'v) rewriting_rules \<Rightarrow> bool" where
  "trs_outermost_terminates R \<longleftrightarrow> no_infinite_steps (outermost_step R)"
end
