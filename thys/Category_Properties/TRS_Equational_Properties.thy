theory TRS_Equational_Properties
  imports Category_Specifications.TRS_Equational_Spec
    TRS_Properties
begin

text \<open>Associativity and commutativity preserve signature correctness in
both directions, including after substitution and insertion in a context.
The equation instances themselves need not be signature-correct.\<close>
lemma equational_instance_arity_correct_iff:
  assumes "(l,r) \<in> equational_axioms FA FC"
  shows "arity_correct A (fo_subst sigma l) \<longleftrightarrow>
    arity_correct A (fo_subst sigma r)"
  using assms by (auto simp: equational_axioms_def)

lemma equational_axiom_step_arity_correct_iff:
  assumes "fo_step A (equational_axioms FA FC) s t"
  shows "arity_correct A s \<longleftrightarrow> arity_correct A t"
proof -
  from assms obtain l r C sigma where member: "(l,r) \<in> equational_axioms FA FC"
    and eq: "s = fo_plug C (fo_subst sigma l)" "t = fo_plug C (fo_subst sigma r)"
    unfolding fo_step_def by blast
  show ?thesis
    using equational_instance_arity_correct_iff[OF member, where A=A and sigma=sigma]
    by (simp add: eq arity_correct_plug_iff)
qed

lemma equational_conversion_arity_correct_iff:
  assumes "equational_conversion A FA FC s t"
  shows "arity_correct A s \<longleftrightarrow> arity_correct A t"
  using assms unfolding equational_conversion_def
  by (induct rule: finite_steps.induct)
    (auto dest: equational_axiom_step_arity_correct_iff)

text \<open>If either endpoint of a conversion respects the signature, every
step can be restricted to signature-correct endpoints. Zero-step conversion
remains reflexive on arbitrary terms.\<close>
lemma equational_conversion_ranked_iff:
  assumes "arity_correct A s \<or> arity_correct A t"
  shows "equational_conversion A FA FC s t \<longleftrightarrow>
    finite_steps (\<lambda>u v. arity_correct A u \<and> arity_correct A v \<and>
      fo_step A (equational_axioms FA FC) u v) s t"
proof
  assume conversion: "equational_conversion A FA FC s t"
  have source: "arity_correct A s"
    using assms equational_conversion_arity_correct_iff[OF conversion] by blast
  from conversion source show "finite_steps (\<lambda>u v. arity_correct A u \<and> arity_correct A v \<and>
      fo_step A (equational_axioms FA FC) u v) s t"
    unfolding equational_conversion_def
  proof (induct rule: finite_steps.induct)
    case (zero s)
    show ?case by (rule finite_steps.zero)
  next
    case (append s u v)
    have correct: "arity_correct A u" "arity_correct A v"
      using append.prems append.hyps
        equational_conversion_arity_correct_iff[of A FA FC s u]
        equational_axiom_step_arity_correct_iff[of A FA FC u v]
      unfolding equational_conversion_def by blast+
    show ?case using append correct by (auto intro: finite_steps.append)
  qed
next
  assume "finite_steps (\<lambda>u v. arity_correct A u \<and> arity_correct A v \<and>
      fo_step A (equational_axioms FA FC) u v) s t"
  then show "equational_conversion A FA FC s t"
    unfolding equational_conversion_def
    by (induct rule: finite_steps.induct)
      (auto intro: finite_steps.zero finite_steps.append)
qed

text \<open>The strict rewrite has correct endpoints for a valid TRS. Equation
conversions propagate correctness backwards and forwards from that rewrite.\<close>
lemma equational_step_arity_correct:
  assumes "trs_problem A R" "equational_step A R FA FC s t"
  shows "arity_correct A s" "arity_correct A t"
  using assms fo_step_arity_correct equational_conversion_arity_correct_iff
  unfolding equational_step_def by blast+

lemma equational_step_ranked_iff:
  assumes problem: "trs_problem A R"
  shows "equational_step A R FA FC s t \<longleftrightarrow>
    (\<exists>u v.
      finite_steps (\<lambda>x y. arity_correct A x \<and> arity_correct A y \<and>
        fo_step A (equational_axioms FA FC) x y) s u \<and>
      (arity_correct A u \<and> arity_correct A v \<and> fo_step A R u v) \<and>
      finite_steps (\<lambda>x y. arity_correct A x \<and> arity_correct A y \<and>
        fo_step A (equational_axioms FA FC) x y) v t)"
  unfolding equational_step_def
  using fo_step_arity_correct[OF problem] equational_conversion_ranked_iff
  by blast

lemma trs_equational_nontermination_iff:
  "\<not> trs_equational_terminates A R FA FC \<longleftrightarrow>
    (\<exists>ts. \<forall>i. equational_step A R FA FC (ts i) (ts (Suc i)))"
  by (simp add: trs_equational_terminates_def no_infinite_steps_def)
end
