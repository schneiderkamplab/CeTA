theory TRS_Innermost_Spec
  imports TRS_Spec_Base Rewriting_Sequences_Spec
begin

text \<open>We use finite first-order terms, simultaneous substitutions and
one-hole contexts. Innermost rewriting allows arbitrary terms and substitutions,
including nonground ones. Variable left sides and extra right-side variables
are not excluded. Input validity is described separately by trs_problem.\<close>

text \<open>A term is irreducible when no rule left side can be instantiated
anywhere inside it.\<close>
definition innermost_normal :: "('f,'v) rewriting_rules \<Rightarrow>
  ('f,'v) fo_term \<Rightarrow> bool" where
  "innermost_normal R t \<longleftrightarrow>
    \<not> (\<exists>l r C sigma. (l,r) \<in> R \<and>
      t = fo_plug C (fo_subst sigma l))"

text \<open>The proper subterms exclude the term itself and include all
subterms of its immediate arguments. A variable has no proper subterms.\<close>
fun proper_subterms ::
  "('f, 'v) fo_term \<Rightarrow> ('f, 'v) fo_term set" where
  "proper_subterms (SVar x) = {}"
| "proper_subterms (SFun f ts) = set ts \<union> \<Union>(proper_subterms ` set ts)"

text \<open>An innermost step contracts a rule instance whose every proper
subterm is irreducible. The surrounding context is arbitrary: another branch
may still contain redexes. This imposes no left-to-right evaluation order.\<close>
definition innermost_step ::
  "('f,'v) rewriting_rules \<Rightarrow> ('f, 'v) fo_term \<Rightarrow> ('f, 'v)
    fo_term \<Rightarrow> bool" where
  "innermost_step R s t \<longleftrightarrow>
    (\<exists>l r C sigma. (l,r) \<in> R \<and>
      (\<forall>u\<in>proper_subterms (fo_subst sigma l). innermost_normal R u) \<and>
      s = fo_plug C (fo_subst sigma l) \<and>
      t = fo_plug C (fo_subst sigma r))"

text \<open>TRS Innermost termination is absence of an infinite sequence
of innermost steps, on arbitrary terms rather than only ground terms. As for
Standard, input validity is the separate predicate trs_problem.\<close>
definition trs_innermost_terminates ::
  "('f,'v) rewriting_rules \<Rightarrow> bool" where
  "trs_innermost_terminates R \<longleftrightarrow>
    no_infinite_steps (innermost_step R)"
end
