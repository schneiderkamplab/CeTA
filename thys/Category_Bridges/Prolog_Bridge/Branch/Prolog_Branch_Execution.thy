theory Prolog_Branch_Execution
  imports "Category_Specifications.Prolog_Branch_Spec" "Category_LP_Bridge.LP_Cut_Representation"
    "Category_LP_Library.LP_Prolog_Finite_Source"
begin

lemma prolog_branch_goals_native:
  "prolog_branch_goals a gs \<Longrightarrow> lpp_branch_lower (cut_tree a) (map cut_igoal gs)"
  by (induction rule: prolog_branch_goals.induct) (auto intro: lpp_branch_lower.intros)

lemma prolog_branch_dispatch:
  "lpp_branch_outcome ts out \<Longrightarrow> lpp_finite_source_builtin ''2:;'' ts out"
  by (simp add: lpp_finite_source_builtin_def lpp_probe_name_def lpp_disequality_predicate_def)

lemma prolog_branch_step_native:
  assumes "prolog_branch_step ''2:;'' ''2:->'' s t"
  shows "(cut_state s,cut_state t) \<in> lpp_atomic_source P B lpp_finite_source_builtin"
  using assms
proof (cases rule: prolog_branch_step.cases)
  case (choice f ts ls b rs gs es)
  have guard: "lpp_choice_left (cut_tree (LFun f ts))"
    using choice by (cases f) (auto simp: lpp_choice_left_def)
  have l: "lpp_branch_lower (cut_tree (LFun f ts)) (map cut_igoal ls)"
    and r: "lpp_branch_lower (cut_tree b) (map cut_igoal rs)"
    using choice by (blast intro: prolog_branch_goals_native)+
  have out: "lpp_finite_source_builtin ''2:;'' [cut_tree (LFun f ts),cut_tree b]
    (LPPBuiltinChoice (map cut_igoal ls) (map cut_igoal rs))"
    by (rule prolog_branch_dispatch) (use guard l r in \<open>auto simp: lpp_branch_outcome_def\<close>)
  show ?thesis using choice lpp_atomic_source.choice[where U=lpp_finite_source_builtin and P=P and B=B, OF out, where gs="map cut_igoal gs" and es="cut_state es"]
    lpp_branch_lower_plain[OF l] lpp_branch_lower_plain[OF r] by simp
next
  case (conditional c cs y ys n ns gs es m k)
  have c: "lpp_branch_lower (cut_tree c) (map cut_igoal cs)"
    and y: "lpp_branch_lower (cut_tree y) (map cut_igoal ys)"
    and n: "lpp_branch_lower (cut_tree n) (map cut_igoal ns)"
    using conditional by (blast intro: prolog_branch_goals_native)+
  have out: "lpp_finite_source_builtin ''2:;'' [cut_tree (LFun (LogicUser ''2:->'') [c,y]),cut_tree n]
    (LPPBuiltinBranch (map cut_igoal cs) (map cut_igoal ys) (map cut_igoal ns))"
    by (rule prolog_branch_dispatch) (use c y n in \<open>auto simp: lpp_branch_outcome_def\<close>)
  have fm: "lp_cut_fresh m (cut_state s)" and fk: "lp_cut_fresh k (cut_state (LogicBarrier m#s))"
    using conditional by (simp only: cut_fresh; assumption)+
  show ?thesis using conditional lpp_atomic_source.branch[where U=lpp_finite_source_builtin and P=P and B=B, OF out, where gs="map cut_igoal gs" and es="cut_state es"
    and m=m and n=k] lpp_branch_lower_plain[OF c] lpp_branch_lower_plain[OF y] lpp_branch_lower_plain[OF n]
    fm fk by simp
qed

end
