theory TRS_Properties
  imports Category_Specifications.TRS_Spec_Base Rewriting_Sequences_Properties
begin
text \<open>Signature correctness is preserved by the two shared term operations.\<close>
lemma correct_subst_term:
  "arity_correct A t \<Longrightarrow> substitution_correct A sigma \<Longrightarrow>
    arity_correct A (fo_subst sigma t)"
  by (induct t) (auto simp: substitution_correct_def list_all_iff)
lemma correct_plug_term:
  "context_correct A C \<Longrightarrow> arity_correct A t \<Longrightarrow>
    arity_correct A (fo_plug C t)"
  by (induct C) (auto simp: list_all_iff)

lemma arity_correct_plug_iff:
  "arity_correct A (fo_plug C t) \<longleftrightarrow>
    context_correct A C \<and> arity_correct A t"
  by (induct C) (auto simp: list_all_iff)
text \<open>Problem validity gives correct rule sides. Substitution and plugging
then give correct endpoints for any strategy using such rule instances.\<close>
lemma trs_problem_arity_correct:
  assumes "trs_problem A R" "(l,r) \<in> R"
  shows "arity_correct A l" "arity_correct A r"
  using assms by (auto simp: trs_problem_def)

lemma trs_problem_instance_arity_correct:
  assumes "trs_problem A R" "(l,r) \<in> R"
    "substitution_correct A sigma" "context_correct A C"
  shows "arity_correct A (fo_plug C (fo_subst sigma l))"
    "arity_correct A (fo_plug C (fo_subst sigma r))"
  using trs_problem_arity_correct[OF assms(1,2)] assms(3,4)
  by (auto intro: correct_plug_term correct_subst_term)
lemma fo_step_arity_correct:
  assumes "trs_problem A R" "fo_step A R s t"
  shows "arity_correct A s" "arity_correct A t"
  using assms trs_problem_instance_arity_correct
  unfolding fo_step_def by blast+
end
