theory Prolog_Uniform_Iteration
  imports "Category_Specifications.Prolog_Dispatch_Spec" "Category_Properties.LP_Variables_Properties"
begin

lemma prolog_uniform_ground_subst:
  assumes "logic_variables t = {}"
  shows "logic_subst s t = t"
proof -
  have "logic_subst s t = logic_subst LVar t"
    by (rule logic_subst_on_variables) (use assms in \<open>auto simp: logic_variables_def\<close>)
  then show ?thesis by simp
qed

lemma prolog_uniform_head_mgu:
  assumes closed: "\<And>x. x\<in>set xs \<Longrightarrow> logic_variables (v x) = {}"
    and domain: "\<And>x. x\<in>set xs \<Longrightarrow> D (v x)" and var: "\<And>x. D (LVar x)"
  shows "logic_mgu D (LAtom p (map v xs)) (LAtom p (map LVar xs))
    (\<lambda>x. if x\<in>set xs then v x else LVar x)"
proof -
  let ?s = "\<lambda>x. if x\<in>set xs then v x else LVar x"
  have stable: "map (logic_subst u) (map v xs) = map v xs" for u
    by (simp add: map_map o_def cong: map_cong add: prolog_uniform_ground_subst[OF closed])
  have image: "map (logic_subst ?s) (map LVar xs) = map v xs"
    by (simp add: map_map o_def cong: map_cong)
  have factor: "\<exists>w. logic_substitution_in D w \<and> (\<forall>x. u x = logic_subst w (?s x))"
    if dom: "logic_substitution_in D u" and eq: "map v xs = map u xs" for u
  proof (intro exI[of _ u] conjI allI)
    show "logic_substitution_in D u" by fact
    fix x
    show "u x = logic_subst u (?s x)"
    proof (cases "x\<in>set xs")
      case True
      have "u x = v x" using eq True by (simp add: map_eq_conv)
      then show ?thesis using prolog_uniform_ground_subst[OF closed[OF True], of u] True by metis
    next
      case False then show ?thesis by simp
    qed
  qed
  show ?thesis unfolding logic_mgu_def
    using stable image factor domain var by (auto simp: logic_substitution_in_def map_map o_def)
qed

end
