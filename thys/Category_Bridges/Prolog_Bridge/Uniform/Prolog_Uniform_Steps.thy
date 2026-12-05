theory Prolog_Uniform_Steps
  imports Prolog_Uniform_Iteration
begin

lemma prolog_uniform_fresh_mark: "\<exists>m. logic_fresh_mark m stack"
proof -
  have goal: "finite (logic_goal_marks g)" for g by (cases g) auto
  have choice: "finite (logic_choice_marks e)" for e by (cases e) (auto intro: goal)
  have "finite (\<Union>(logic_choice_marks ` set stack))" by (auto intro: choice)
  then obtain m where "m \<notin> \<Union>(logic_choice_marks ` set stack)"
    using ex_new_if_finite[OF infinite_UNIV_nat] by blast
  then show ?thesis unfolding logic_fresh_mark_def by blast
qed

lemma prolog_uniform_dispatch_iteration:
  assumes first: "logic_slice P q (length xs) = c#cs" and index: "c<length P"
    and clause: "P!c = (LAtom q (map SVar xs),[LogicAtom (LAtom q body)])"
    and ordinary: "\<not> reserved q"
    and closed: "\<And>x. x\<in>set xs \<Longrightarrow> logic_variables (v x) = {}"
    and valid: "\<And>x. x\<in>set xs \<Longrightarrow> logic_rational (v x) \<and>
      logic_tree_arity_correct (logic_symbol_arity A) (v x)"
  shows "\<exists>rest. tranclp (prolog_dispatch_step A reserved builtin P)
    (LogicGoals [LogicAtom (LAtom q (map v xs))] # es)
    (LogicGoals [LogicAtom (LAtom q (map (logic_eval (\<lambda>x. if x\<in>set xs then v x else LVar x)) body))] # rest)"
proof -
  let ?s = "\<lambda>x. if x\<in>set xs then v x else LVar x"
  let ?a = "LAtom q (map v xs)"
  let ?start = "LogicGoals [LogicAtom ?a] # es"
  obtain m where fresh: "logic_fresh_mark m ?start" using prolog_uniform_fresh_mark by blast
  let ?rest = "map (\<lambda>j. LogicClause [LogicAtom ?a] j m) cs @ LogicBarrier m # es"
  let ?middle = "LogicClause [LogicAtom ?a] c m # ?rest"
  have defined: "(LAtom q (map SVar xs),[LogicAtom (LAtom q body)])\<in>set P"
    using nth_mem[OF index] clause by simp
  have enter: "prolog_dispatch_step A reserved builtin P ?start ?middle"
    by (rule prolog_dispatch_step.ordinary)
      (use ordinary defined in auto, use logic_cut_step.case_call[OF fresh, where P=P] in \<open>simp add: first\<close>)
  have apart: "logic_freshening id (map v xs) (map SVar xs @ body)"
    by (simp add: logic_freshening_def image_image closed)
  have mgu: "logic_mgu (\<lambda>t. logic_rational t \<and> logic_tree_arity_correct (logic_symbol_arity A) t)
      ?a (LAtom q (map LVar xs)) ?s"
    by (rule prolog_uniform_head_mgu) (use closed valid in auto)
  have resolve: "logic_cut_step A logic_rational P ?middle
     (LogicGoals [LogicAtom (LAtom q (map (logic_eval ?s) body))] # ?rest)"
    using logic_cut_step.resolve[where A=A and D=logic_rational and P=P and c=c and a="?a"
      and gs="[]" and r=id and s="?s" and m=m and es="?rest", OF index]
      apart mgu by (simp add: clause map_map o_def)
  show ?thesis
    apply (rule exI[of _ ?rest])
    apply (rule tranclp.trancl_into_trancl[where b="?middle"])
     apply (rule tranclp.r_into_trancl, rule enter)
    apply (rule prolog_dispatch_step.ordinary[OF _ resolve])
    by simp
qed

end
