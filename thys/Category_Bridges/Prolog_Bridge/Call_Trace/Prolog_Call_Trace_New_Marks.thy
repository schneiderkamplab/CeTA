theory Prolog_Call_Trace_New_Marks
  imports Prolog_Call_Trace_Scopes
begin

lemma call_rank_scoped_goal:
  "cut_rank_runtime_goal (cut_igoal_back (lp_cut_scope_goal r g)) =
    logic_scope_goal r (cut_rank_runtime_goal (cut_igoal_back g))"
  by (cases g) simp_all

lemma call_rank_scoped_choice:
  "cut_rank_choice (cut_ichoice_back (lp_cut_scope_entry r e)) =
    logic_scope_choice r (cut_rank_choice (cut_ichoice_back e))"
  by (cases e) (simp_all add: map_map o_def call_rank_scoped_goal)

lemma call_rank_scoped_stack:
  "prolog_ranked_stack (map (lp_cut_scope_entry r) s) =
    map (logic_scope_choice r) (prolog_ranked_stack s)"
  by (simp add: lpc_no_scope_state_eval[symmetric] map_map o_def call_rank_scoped_choice)

lemma call_checked_stack_marks:
  assumes checked: "list_all prolog_checked_entry s"
  shows "prolog_stack_marks (prolog_ranked_stack s) = (\<Union>e\<in>set s. lp_cut_entry_scopes e)"
proof -
  have marks: "prolog_stack_marks hs = (\<Union>e\<in>set ss. lp_cut_entry_scopes e)"
    if image: "prolog_stack_image ss hs" for ss hs
    using image by (induct rule: list_all2_induct)
      (simp_all add: prolog_stack_marks_def prolog_entry_image_marks)
  show ?thesis by (rule marks[OF conjunct1[OF prolog_checked_stack_read[OF checked]]])
qed

lemma prolog_cut_append_new_marks:
  assumes edge: "logic_cut_step A D P s t"
    and disjoint: "(prolog_stack_marks t - prolog_stack_marks s) \<inter> prolog_stack_marks bs = {}"
  shows "\<exists>ds. logic_cut_step A D P (s@bs) (t@ds) \<and> set ds \<subseteq> set bs"
  using edge disjoint
proof (induct rule: logic_cut_step.induct)
  case (admin s t)
  then show ?case using prolog_admin_append[of s t bs] by (blast intro: logic_cut_step.admin)
next
  case (case_call m f ts gs es)
  then have "logic_fresh_mark m (LogicGoals (LogicAtom (LAtom f ts)#gs)#(es@bs))"
    by (auto simp: logic_fresh_mark_def prolog_stack_marks_def)
  then show ?case using logic_cut_step.case_call[where A=A and D=D and P=P and es="es@bs" and m=m and f=f and ts=ts and gs=gs]
    by (auto intro!: exI[of _ bs])
next
  case (meta m f ts gs es body)
  then have "logic_fresh_mark m (LogicGoals (LogicMeta (LFun f ts)#gs)#(es@bs))"
    by (auto simp: logic_fresh_mark_def prolog_stack_marks_def)
  with meta show ?case by (auto intro!: exI[of _ bs] logic_cut_step.meta)
qed (auto simp only: append_Cons intro!: exI[of _ bs] conjI subset_refl intro: logic_cut_step.intros)

lemma prolog_execution_append_new_marks:
  assumes edge: "prolog_execution_step A reserved sig P s t"
    and disjoint: "(prolog_stack_marks t - prolog_stack_marks s) \<inter> prolog_stack_marks bs = {}"
  shows "\<exists>ds. prolog_execution_step A reserved sig P (s@bs) (t@ds) \<and> set ds \<subseteq> set bs"
  using edge
proof cases
  case ordinary
  have "s \<noteq> []" using ordinary(2) by (cases rule: logic_cut_step.cases; auto)
  with ordinary have guard: "prolog_ordinary reserved P (s@bs)" using prolog_ordinary_append by blast
  show ?thesis using prolog_cut_append_new_marks[OF ordinary(2) disjoint] guard
    by (blast intro: prolog_execution_step.ordinary)
next
  case numeric then show ?thesis using prolog_numeric_append[where bs=bs]
    by (blast intro: prolog_execution_step.numeric)
qed

lemma prolog_call_trace_append_new_marks:
  assumes edge: "prolog_call_trace_step A reserved sig L P s t"
    and disjoint: "(prolog_stack_marks t - prolog_stack_marks s) \<inter> prolog_stack_marks bs = {}"
  shows "\<exists>ds. prolog_call_trace_step A reserved sig L P (s@bs) (t@ds) \<and> set ds \<subseteq> set bs"
  using edge disjoint
proof cases
  case base
  obtain ds where step: "prolog_execution_step A reserved sig P (s@bs) (t@ds)" and subset: "set ds \<subseteq> set bs"
    using prolog_execution_append_new_marks[OF base disjoint] by blast
  show ?thesis by (intro exI[of _ ds] conjI prolog_call_trace_step.base[OF step] subset)
next
  case (probe f keep m gs es n g args)
  have freshM: "logic_fresh_mark m (LogicGoals gs # (es@bs))" and freshN: "logic_fresh_mark n (LogicBarrier m # LogicGoals gs # (es@bs))"
    using probe disjoint by (auto simp: logic_fresh_mark_def prolog_stack_marks_def)
  show ?thesis
    apply (rule exI[of _ bs])
    using prolog_call_trace_step.probe[OF probe(3) freshM freshN, where A=A and reserved=reserved and S=sig and P=P and g=g and args=args]
    by (simp add: probe(1,2))
qed (auto intro!: exI[of _ bs] prolog_call_trace_step.list_success prolog_call_trace_step.list_failure)

lemma prolog_call_trace_append_path:
  assumes path: "prolog_public_trace (prolog_call_trace_step A reserved sig L P) s us t"
    and bounds: "\<forall>(v,w)\<in>set (zip (s#us) us).
      (prolog_stack_marks w - prolog_stack_marks v) \<inter> prolog_stack_marks bs = {}"
    and progress: "us\<noteq>[]"
  shows "\<exists>ds. tranclp (prolog_call_trace_step A reserved sig L P) (s@bs) (t@ds)
    \<and> set ds \<subseteq> set bs"
  using path bounds progress
proof (induct us arbitrary: s bs)
  case Nil then show ?case by simp
next
  case (Cons u us)
  obtain fs where edge: "prolog_call_trace_step A reserved sig L P (s@bs) (u@fs)"
    and subset: "set fs \<subseteq> set bs"
    using prolog_call_trace_append_new_marks[of A reserved sig L P s u bs] Cons.prems by auto
  show ?case
  proof (cases "us=[]")
    case True then show ?thesis using Cons.prems edge subset by (auto intro: tranclp.r_into_trancl)
  next
    case False
    have marks: "prolog_stack_marks fs \<subseteq> prolog_stack_marks bs"
      using subset by (auto simp: prolog_stack_marks_def)
    have bounds: "\<forall>(v,w)\<in>set (zip (u#us) us).
      (prolog_stack_marks w - prolog_stack_marks v) \<inter> prolog_stack_marks fs = {}"
      using Cons.prems(2) marks by (auto split: prod.splits; blast)
    obtain ds where tail: "tranclp (prolog_call_trace_step A reserved sig L P) (u@fs) (t@ds)"
      and "set ds \<subseteq> set fs"
      using Cons.hyps[OF _ bounds False] Cons.prems(1) by auto
    then show ?thesis using edge subset by (blast intro: tranclp_into_tranclp2)
  qed
qed

end
