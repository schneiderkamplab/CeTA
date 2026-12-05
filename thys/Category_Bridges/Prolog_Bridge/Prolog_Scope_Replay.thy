theory Prolog_Scope_Replay
  imports Prolog_Stack_Extension "Category_Properties.LP_Cut_Execution_Properties"
begin

lemma prolog_ordinary_scopes:
  "prolog_ordinary reserved P (map (logic_scope_choice r) s) = prolog_ordinary reserved P s"
  by (induct reserved P s rule: prolog_ordinary.induct; simp_all)

lemma prolog_scope_goal_maps:
  "map (logic_scope_goal r) (map (logic_goal_map f) gs) =
    map (logic_goal_map f) (map (logic_scope_goal r) gs)"
  by (induct gs) (simp_all add: logic_scope_goal_map)

lemma prolog_numeric_scopes:
  "prolog_numeric_step sig s t \<Longrightarrow> prolog_numeric_step sig (map (logic_scope_choice r) s)
    (map (logic_scope_choice r) t)"
  apply (induct rule: prolog_numeric_step.induct)
  subgoal for cmp x y held a b S gs es
    using prolog_numeric_step.compare[where cmp=cmp and x=x and y=y and held=held and a=a and b=b and S=S
      and gs="map (logic_scope_goal r) gs" and es="map (logic_scope_choice r) es"]
    by (cases held; simp)
  subgoal by (simp only: list.map logic_scope_choice.simps logic_scope_goal.simps prolog_scope_goal_maps; rule prolog_numeric_step.assign_var)
  subgoal by (simp only: list.map logic_scope_choice.simps logic_scope_goal.simps; rule prolog_numeric_step.assign_equal)
  subgoal by (simp only: list.map logic_scope_choice.simps logic_scope_goal.simps; rule prolog_numeric_step.assign_fail)
  done

lemma prolog_execution_scopes:
  assumes edge: "prolog_execution_step A reserved sig P s t" and inj: "inj r"
  shows "prolog_execution_step A reserved sig P (map (logic_scope_choice r) s) (map (logic_scope_choice r) t)"
  using edge by cases (auto simp: prolog_ordinary_scopes intro: prolog_execution_step.intros
    logic_cut_step_scopes[OF _ inj] prolog_numeric_scopes)

lemma prolog_trace_scopes:
  assumes path: "prolog_public_trace (prolog_execution_step A reserved sig P) s us t" and inj: "inj r"
  shows "prolog_public_trace (prolog_execution_step A reserved sig P)
    (map (logic_scope_choice r) s) (map (map (logic_scope_choice r)) us) (map (logic_scope_choice r) t)"
  using path by (induct us arbitrary: s) (auto intro: prolog_execution_scopes[OF _ inj])

lemma prolog_finite_marks: "finite (prolog_stack_marks bs)"
proof -
  have "finite (logic_goal_marks g)" for g by (cases g) auto
  then have "finite (logic_choice_marks e)" for e by (cases e) auto
  then show ?thesis by (auto simp: prolog_stack_marks_def)
qed

lemma prolog_repeat_core:
  assumes path: "prolog_public_trace (prolog_execution_step A reserved sig P) core (u#us) (core@extra)"
    and fixed: "\<And>r. inj r \<Longrightarrow> map (logic_scope_choice r) core = core"
  shows "\<exists>suffix. tranclp (prolog_execution_step A reserved sig P) (core@saved) (core@suffix)"
proof -
  let ?r = "\<lambda>n::nat. Suc (Max (prolog_stack_marks saved)) + n"
  let ?rename = "map (logic_scope_choice ?r)"
  have inj: "inj ?r" by (simp add: inj_on_def)
  have outside: "?r n \<notin> prolog_stack_marks saved" for n
    using Max_ge[OF prolog_finite_marks[of saved], of "?r n"] by force
  have fresh: "prolog_stack_marks w \<inter> prolog_stack_marks saved = {}"
    if "w \<in> set (?rename u # map ?rename us)" for w
    using that outside by (auto simp: prolog_stack_marks_def logic_scope_choice_marks)
  have renamed: "prolog_public_trace (prolog_execution_step A reserved sig P) core
    (?rename u # map ?rename us) (core @ ?rename extra)"
    using prolog_trace_scopes[OF path inj] by (simp only: list.map map_append fixed[OF inj])
  show ?thesis using prolog_trace_append_progress[OF renamed fresh] by (auto simp: append_assoc)
qed

theorem prolog_public_trace_nontermination:
  assumes query: "logic_query (logic_symbol_arity A) (LogicUser p) modes (LAtom (LogicUser p) ts)"
    and initial: "prolog_public_trace (prolog_execution_step A reserved sig P)
      [LogicGoals [LogicAtom (LAtom p (map logic_embed ts))]] prefix (core@before)"
    and loop: "prolog_public_trace (prolog_execution_step A reserved sig P) core (u#us) (core@after)"
    and fixed: "\<And>r. inj r \<Longrightarrow> map (logic_scope_choice r) core = core"
  shows "\<not> prolog_execution_terminates A reserved sig P p modes"
proof -
  let ?R = "prolog_execution_step A reserved sig P"
  have path: "rtranclp ?R s t" if "prolog_public_trace ?R s states t" for s states t
    using that by (induct states arbitrary: s) (auto intro: converse_rtranclp_into_rtranclp)
  let ?C = "{core@suffix |suffix. True}"
  have member: "core@before \<in> ?C" by blast
  have repeat: "\<exists>y\<in>?C. tranclp ?R x y" if "x \<in> ?C" for x
    using that prolog_repeat_core[OF loop fixed] by blast
  show ?thesis by (rule prolog_public_loop_nontermination[OF query path[OF initial] member repeat])
qed

end
