theory LP_Cut_Rational_Properties
  imports LP_Cut_Arity_Properties LP_Domain_Properties
begin

abbreviation logic_rational_goal where
  "logic_rational_goal g \<equiv> list_all logic_rational (logic_goal_terms g)"

fun logic_rational_choice where
  "logic_rational_choice (LogicGoals gs) = list_all logic_rational_goal gs"
| "logic_rational_choice (LogicClause gs c m) = list_all logic_rational_goal gs"
| "logic_rational_choice (LogicBarrier m) = True"

lemma logic_rational_prune:
  "list_all logic_rational_choice es \<Longrightarrow> list_all logic_rational_choice (logic_prune m es)"
  by (induct es) (auto split: logic_choice.splits)

lemma logic_rational_admin:
  "logic_admin s = Some t \<Longrightarrow> list_all logic_rational_choice s \<Longrightarrow> list_all logic_rational_choice t"
  by (induct s rule: logic_admin.induct) (auto split: logic_goal.splits intro: logic_rational_prune)

lemma logic_rational_lower:
  "logic_lower m t gs \<Longrightarrow> logic_rational t \<Longrightarrow> list_all logic_rational_goal gs"
  by (induct rule: logic_lower.induct) (auto dest: logic_rational_arguments)

lemma logic_arguments_map_rational [simp]:
  "logic_arguments (logic_atom_map f a) = map f (logic_arguments a)"
  by (cases a) simp

lemma logic_rational_map_goal:
  assumes "\<And>x. logic_rational (s x)" "logic_rational_goal g"
  shows "logic_rational_goal (logic_goal_map (logic_subst s) g)"
  using assms by (cases g) (auto simp: list_all_iff split: logic_atom.splits intro: logic_rational_substitution)

lemma logic_rational_bind_goal:
  assumes "\<And>x. logic_rational (s x)"
  shows "logic_rational_goal (logic_bind_cut m (logic_subst s \<circ> logic_eval (LVar \<circ> r)) g)"
proof -
  have eq: "logic_subst s \<circ> logic_eval (LVar \<circ> r) = logic_eval (s \<circ> r)"
    by (rule ext) (simp add: logic_subst_composition o_def)
  have rat: "logic_rational (logic_eval (s \<circ> r) t)" for t
    by (rule logic_rational_substitution[OF logic_embed_rational]) (simp add: assms)
  show ?thesis unfolding eq by (cases g)
    (auto simp: list_all_iff split: logic_atom.splits intro: rat)
qed

lemma logic_rational_map_goals:
  "logic_substitution_in logic_rational s \<Longrightarrow> list_all logic_rational_goal gs \<Longrightarrow>
   list_all logic_rational_goal (map (logic_goal_map (logic_subst s)) gs)"
  by (induct gs) (auto simp: logic_substitution_in_def intro: logic_rational_map_goal)

theorem logic_cut_step_rational:
  assumes step: "logic_cut_step A logic_rational P s t" and ok: "list_all logic_rational_choice s"
  shows "list_all logic_rational_choice t"
  using step ok
proof (cases rule: logic_cut_step.cases)
  case (resolve c ren a gs sigma m es)
  have images: "logic_rational (sigma x)" for x
    using resolve unfolding logic_mgu_def logic_substitution_in_def by blast
  have tail: "list_all logic_rational_goal gs" using resolve ok by simp
  have mapped: "list_all logic_rational_goal (map (logic_goal_map (logic_subst sigma)) gs)"
    by (rule logic_rational_map_goals[OF _ tail]) (simp add: logic_substitution_in_def images)
  have bound: "list_all logic_rational_goal (map (logic_bind_cut m (logic_subst sigma \<circ> logic_eval (LVar \<circ> ren))) (snd (P!c)))"
    by (simp add: list_all_iff logic_rational_bind_goal[OF images, unfolded list_all_iff])
  show ?thesis using resolve ok mapped bound by simp
next
  case (unify a b sigma gs es)
  have images: "logic_rational (sigma x)" for x
    using unify unfolding logic_mgu_def logic_substitution_in_def by blast
  have tail: "list_all logic_rational_goal gs" using unify ok by simp
  have mapped: "list_all logic_rational_goal (map (logic_goal_map (logic_subst sigma)) gs)"
    by (rule logic_rational_map_goals[OF _ tail]) (simp add: logic_substitution_in_def images)
  show ?thesis using unify ok mapped by simp
qed (use ok in \<open>auto simp: list_all_iff intro: logic_rational_admin[unfolded list_all_iff, rule_format] logic_rational_lower[unfolded list_all_iff, rule_format]\<close>)

theorem logic_cut_reachable_rational:
  assumes "rtranclp (logic_cut_step A logic_rational P)
     [LogicGoals [LogicAtom (LAtom p (map logic_embed ts))]] s"
  shows "list_all logic_rational_choice s"
  using assms by (induct rule: rtranclp_induct) (simp add: list_all_iff logic_embed_rational, blast intro: logic_cut_step_rational)

end
