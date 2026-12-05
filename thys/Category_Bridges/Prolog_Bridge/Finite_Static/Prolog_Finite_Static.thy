theory Prolog_Finite_Static
  imports "Category_Prolog_Head_Match_Bridge.Prolog_Head_Match"
    "Category_Prolog_Static_Properties.Prolog_Static_Dispatch" "Category_Properties.LP_Cut_Rational_Properties"
begin

lemma prolog_atom_correct_args:
  "logic_atom_correct A Q a = (length (logic_arguments a) = A (logic_predicate a) \<and> list_all Q (logic_arguments a))"
  by (cases a) simp

lemma prolog_valid_runtime_goal:
  assumes "logic_runtime_goal_correct A g" "logic_rational_goal g"
    "t \<in> set (prolog_match_terms prolog_call_tree id g)"
  shows "prolog_match_domain A t"
  using assms by (cases g) (auto simp: prolog_atom_correct_args list_all_iff intro: logic_rational_function
    logic_tree_arity_correct.application[unfolded list_all_iff] split: logic_atom.splits)

lemma prolog_valid_pending:
  "list_all (logic_runtime_goal_correct A) gs \<Longrightarrow> list_all logic_rational_goal gs \<Longrightarrow>
   \<forall>t\<in>prolog_pending_terms gs. prolog_match_domain A t"
  unfolding list_all_iff set_concat set_map by (blast dest: prolog_valid_runtime_goal[unfolded list_all_iff])

lemma prolog_embedded_application_rational:
  "logic_rational (LFun f (map logic_embed ts))"
  using logic_embed_rational[of "SFun f ts"] by simp

lemma prolog_valid_source_goal:
  assumes "logic_goal_correct A g" "t \<in> set (prolog_match_terms prolog_head_tree logic_embed g)"
  shows "prolog_match_domain A t"
  using assms by (cases g) (auto simp: prolog_atom_correct_args list_all_iff intro: prolog_embedded_application_rational logic_embed_rational
    logic_tree_arity_correct.application[unfolded list_all_iff] split: logic_atom.splits)

lemma prolog_valid_clause:
  assumes prob: "logic_cut_problem A P p modes" and index: "c < length P"
  shows "\<forall>t\<in>insert (prolog_head_tree (fst (P!c))) (prolog_body_terms (snd (P!c))). prolog_match_domain A t"
proof -
  have valid: "logic_goal_correct A (LogicAtom (fst (P!c)))" "list_all (logic_goal_correct A) (snd (P!c))"
    using prob nth_mem[OF index] by (auto simp: logic_cut_problem_def case_prod_unfold)
  have head: "prolog_match_domain A (prolog_head_tree (fst (P!c)))"
    by (rule prolog_valid_source_goal[OF valid(1)]) simp
  have body: "\<forall>t\<in>prolog_body_terms bs. prolog_match_domain A t" if "list_all (logic_goal_correct A) bs" for bs
    using that unfolding list_all_iff set_concat set_map by (blast dest: prolog_valid_source_goal)
  show ?thesis using head body[OF valid(2)] by blast
qed

lemma prolog_closed_cut_edge:
  fixes P :: "(string,string) logic_cut_program"
  assumes prob: "logic_cut_problem A P p modes" and step: "logic_cut_step A logic_rational P s t"
    and correct: "logic_runtime_state_correct A s" and rat: "list_all logic_rational_choice s"
    and safe: "list_all (prolog_static_choice allowed) s"
    and ordinary: "\<And>f ts gs es. s = LogicGoals (LogicAtom (LAtom f ts) # gs) # es \<Longrightarrow> (f,length ts) \<notin> B"
  shows "(cut_state s,cut_state t) \<in> lpp_atomic_source (cut_program P) B U"
  using step
proof (cases rule: logic_cut_step.cases)
  case admin then show ?thesis by (auto intro: prolog_finite_admin_step)
next
  case (case_call m f ts gs es)
  have inactive: "\<not> lpp_builtin_active B (cut_state s)"
    using case_call ordinary[OF case_call(1)] by (auto simp: lpp_builtin_active_def)
  have fresh: "lp_cut_fresh m (cut_state s)" using case_call by (simp only: case_call(1) cut_fresh)
  have edge: "(cut_state s,cut_state t) \<in> lp_cut_mgu_source (cut_program P)"
    using lp_cut_mgu_source.case_call[where P="cut_program P" and f=f and ts="map cut_tree ts"
      and m=m and gs="map cut_igoal gs" and es="cut_state es"] fresh case_call
    by (simp add: cut_slice map_map o_def)
  show ?thesis by (rule lpp_atomic_source.base[OF inactive edge])
next
  case (resolve c r a gs sigma m es)
  have live: "\<forall>t\<in>insert (prolog_call_tree a) (prolog_pending_terms gs). prolog_match_domain A t"
  proof -
    have all: "\<forall>t\<in>prolog_pending_terms (LogicAtom a # gs). prolog_match_domain A t"
      by (rule prolog_valid_pending) (use correct rat resolve(1) in auto)
    show ?thesis using all by simp
  qed
  note allterms = prolog_valid_clause[OF prob resolve(3)]
  show ?thesis unfolding resolve(1,2) by (rule prolog_successful_head_step,
    rule prolog_successful_renamed_head[OF resolve(3) prod.collapse[symmetric] resolve(4) _ resolve(5)])
    (use allterms live in blast)
next
  case (backtrack c r a gs m)
  obtain f ts where a: "a = LAtom f ts" by (cases a) auto
  obtain h us where h: "fst (P!c) = LAtom h us" by (cases "fst (P!c)") auto
  have live: "prolog_match_domain A (prolog_call_tree a)" using correct rat backtrack(1)
    by (intro prolog_valid_runtime_goal[where g="LogicAtom a"]) auto
  note head = prolog_valid_clause[OF prob backtrack(2)]
  show ?thesis unfolding backtrack(1) a by (rule prolog_failed_head_step,
    rule prolog_failed_renamed_head[OF backtrack(2) h])
    (use live head backtrack(3,4) in \<open>auto simp: a h\<close>)
next
  case (unify a b sigma gs es)
  have all: "\<forall>t\<in>prolog_pending_terms (LogicUnify a b#gs). prolog_match_domain A t"
    by (rule prolog_valid_pending) (use correct rat unify(1) in simp_all)
  have valid: "\<forall>t\<in>insert a (insert b (prolog_pending_terms gs)). prolog_match_domain A t"
    using all by simp
  show ?thesis unfolding unify(1,2) by (rule prolog_standalone_unification_success[OF prolog_unification_success.unify[OF valid unify(3)]])
next
  case (unify_fail a b gs)
  show ?thesis unfolding unify_fail(1) by (rule prolog_standalone_unification_failure,
    rule prolog_unification_failure.backtrack)
    (use correct rat unify_fail in \<open>auto simp: prolog_unifiable_def logic_substitution_in_def\<close>)
qed (use safe in auto)

lemma prolog_static_cut_edge:
  fixes P :: "(string,string) logic_cut_program"
  assumes prob: "logic_cut_problem A P p modes" and step: "logic_cut_step A logic_rational P s t"
    and correct: "logic_runtime_state_correct A s" and rat: "list_all logic_rational_choice s"
    and safe: "list_all (prolog_static_choice allowed) s"
    and ordinary: "\<And>f n. allowed f \<Longrightarrow> (f,n) \<notin> B"
  shows "(cut_state s,cut_state t) \<in> lpp_atomic_source (cut_program P) B U"
  by (rule prolog_closed_cut_edge[OF prob step correct rat safe]) (use safe ordinary in auto)

end
