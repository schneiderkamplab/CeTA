theory Prolog_Call_Trace_Probe_Rows
  imports Prolog_Call_Trace_Renamed_Control
begin

lemma call_attached_probe:
  assumes checked: "lpp_no_return_probe m n ss tt"
    and scopes: "m\<notin>lpc_rest_scopes rest" "n\<notin>lpc_rest_scopes rest"
  shows "lpp_no_plain_probe m n (lpc_no_attach_finite rest ss) (lpc_no_attach_finite rest tt)"
proof -
  obtain f g ts gs payload saved where name: "lpp_probe_name f"
    and src: "ss=(LPCGoals (LPCAtom (Fun (LPCUser f) [Fun (LPCUser g) ts])#gs),payload)#saved"
    and outer: "lp_cut_fresh m (LPCGoals gs#map fst saved)"
    and inner: "lp_cut_fresh n (LPCBarrier m#LPCGoals gs#map fst saved)"
    and tgt: "tt=lpp_probe_stack (Fun (LPCUser g) ts) (f=''1:once'') m n gs payload saved"
    by (rule lpp_no_return_probe_cases[OF checked]) (rule that; assumption)
  have f1: "lp_cut_fresh m (lpc_no_attach_finite rest ((LPCGoals gs,payload)#saved))"
    by (rule call_attach_finite_fresh[OF _ scopes(1)]) (simp add: outer)
  have f2: "lp_cut_fresh n (lpc_no_attach_finite rest ((LPCBarrier m,payload)#(LPCGoals gs,payload)#saved))"
    by (rule call_attach_finite_fresh[OF _ scopes(2)]) (simp add: inner)
  show ?thesis using f1 f2 name by (cases "f=''1:once''"; simp add: src tgt lpp_no_plain_probe_def
    lpp_no_return_probe_def lpp_probe_stack_def lpp_probe_goals_def lpp_probe_else_def
    lpc_no_attach_finite_def map_map o_def)
qed

end
