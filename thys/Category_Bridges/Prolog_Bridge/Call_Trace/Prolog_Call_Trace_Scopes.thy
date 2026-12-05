theory Prolog_Call_Trace_Scopes
  imports Prolog_Call_Trace_Checked_Prefix
begin

lemma prolog_call_trace_scopes:
  assumes edge: "prolog_call_trace_step A reserved sig L P s t" and inj: "inj r"
  shows "prolog_call_trace_step A reserved sig L P (map (logic_scope_choice r) s) (map (logic_scope_choice r) t)"
  using edge
proof cases
  case (probe f keep m gs es n g args)
  note outer = logic_scope_fresh[OF inj probe(4)]
  note inner = logic_scope_fresh[OF inj probe(5)]
  have freshM: "logic_fresh_mark (r m) (LogicGoals (map (logic_scope_goal r) gs)#map (logic_scope_choice r) es)" using outer by simp
  have freshN: "logic_fresh_mark (r n) (LogicBarrier (r m)#LogicGoals (map (logic_scope_goal r) gs)#map (logic_scope_choice r) es)" using inner by simp
  show ?thesis using prolog_call_trace_step.probe[OF probe(3) freshM freshN, where A=A and reserved=reserved and S=sig and P=P and g=g and args=args]
    by (cases keep; simp add: probe(1,2))
qed (auto intro: prolog_call_trace_step.intros prolog_execution_scopes[OF _ inj])

lemma prolog_call_trace_append:
  assumes edge: "prolog_call_trace_step A reserved sig L P s t"
    and disjoint: "prolog_stack_marks t \<inter> prolog_stack_marks bs = {}"
  shows "\<exists>ds. prolog_call_trace_step A reserved sig L P (s@bs) (t@ds) \<and> set ds \<subseteq> set bs"
  using edge disjoint
proof cases
  case base
  then show ?thesis using disjoint prolog_execution_append by (blast intro: prolog_call_trace_step.base)
next
  case (probe f keep m gs es n g args)
  have freshM: "logic_fresh_mark m (LogicGoals gs # (es@bs))" and freshN: "logic_fresh_mark n (LogicBarrier m # LogicGoals gs # (es@bs))"
    using probe disjoint by (auto simp: logic_fresh_mark_def prolog_stack_marks_def)
  show ?thesis
    apply (rule exI[of _ bs])
    using prolog_call_trace_step.probe[OF probe(3) freshM freshN, where A=A and reserved=reserved and S=sig and P=P and g=g and args=args]
    by (simp add: probe(1,2))
qed (auto intro!: exI[of _ bs] prolog_call_trace_step.list_success prolog_call_trace_step.list_failure)

end
