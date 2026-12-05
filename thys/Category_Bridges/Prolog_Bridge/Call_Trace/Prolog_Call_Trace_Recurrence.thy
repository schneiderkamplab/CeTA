theory Prolog_Call_Trace_Recurrence
  imports Prolog_Call_Trace_Scopes Prolog_Call_Trace_Attachment
begin

abbreviation prolog_recurrent_call_stack where
  "prolog_recurrent_call_stack a gs es \<equiv> prolog_ranked_stack (LPCGoals (LPCAtom a#gs)#es)"

theorem prolog_checked_call_family:
  assumes checked: "lpp_no_call_trace_check fuel P reserved vs calls edges a"
    and replay: "\<And>b c steps pending payload frames gs es.
      (b,steps)\<in>set edges \<Longrightarrow> b\<in>set calls \<Longrightarrow> c\<in>set calls \<Longrightarrow>
      lpp_no_return_trace fuel P reserved [(LPCGoals [LPCAtom b],map Var vs)] steps
        ((LPCGoals (LPCAtom c#pending),payload)#frames) \<Longrightarrow>
      lpp_no_return_boundaries [(LPCGoals [LPCAtom b],map Var vs)] steps \<Longrightarrow> steps\<noteq>[] \<Longrightarrow>
      \<exists>hs fs. tranclp R (prolog_recurrent_call_stack b gs es) (prolog_recurrent_call_stack c hs fs)"
  shows "\<exists>C. prolog_recurrent_call_stack a rest saved \<in> C \<and>
    (\<forall>x\<in>C. \<exists>y\<in>C. tranclp R x y)"
proof -
  let ?C = "{prolog_recurrent_call_stack b gs es |b gs es. b \<in> set calls}"
  have initial: "a \<in> set calls" and edges: "\<forall>b\<in>set calls. \<exists>steps. (b,steps)\<in>set edges \<and>
      lpp_no_call_trace_edge fuel P reserved vs calls b steps"
    using checked by (auto simp: lpp_no_call_trace_check_def list_all_iff list_ex_iff)
  have succ: "\<exists>y\<in>?C. tranclp R x y" if member: "x\<in>?C" for x
  proof -
    obtain b gs es where b: "b\<in>set calls" and x: "x = prolog_recurrent_call_stack b gs es" using member by blast
    obtain steps where listed: "(b,steps)\<in>set edges" and edge: "lpp_no_call_trace_edge fuel P reserved vs calls b steps"
      using b edges by blast
    obtain c pending payload frames where c: "c\<in>set calls" and trace:
      "lpp_no_return_trace fuel P reserved [(LPCGoals [LPCAtom b],map Var vs)] steps ((LPCGoals (LPCAtom c#pending),payload)#frames)"
      and boundary: "lpp_no_return_boundaries [(LPCGoals [LPCAtom b],map Var vs)] steps" and progress: "steps\<noteq>[]"
      using lpp_no_call_trace_edge_sound[OF edge] by blast
    show ?thesis using replay[OF listed b c trace boundary progress, of gs es] c x by blast
  qed
  show ?thesis using initial succ by (intro exI[of _ ?C]) blast
qed

end
