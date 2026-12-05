theory Prolog_Disequality_Properties
  imports "Category_Specifications.Prolog_Disequality_Spec" LP_Variables_Properties
begin

lemma prolog_ground_unifiable_iff_equal:
  assumes "logic_variables a = {}" "logic_variables b = {}"
  shows "prolog_unifiable A a b \<longleftrightarrow> a = b"
proof -
  have fixed: "logic_subst s t = t" if "logic_variables t = {}" for s t
  proof -
    have "logic_subst s t = logic_subst LVar t"
      by (rule logic_subst_on_variables) (use that in \<open>auto simp: logic_variables_def\<close>)
    then show ?thesis by simp
  qed
  show ?thesis unfolding prolog_unifiable_def
    using fixed[OF assms(1)] fixed[OF assms(2)]
    by (auto simp: logic_substitution_in_def intro!: exI[of _ LVar])
qed

end
