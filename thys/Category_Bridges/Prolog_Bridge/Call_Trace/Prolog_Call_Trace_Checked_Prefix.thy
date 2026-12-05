theory Prolog_Call_Trace_Checked_Prefix
  imports Prolog_Call_Trace_Prefix
begin

definition prolog_call_trace_prefix_query where
  "prolog_call_trace_prefix_query xml = (case parse_xml_string lpp_call_trace_certificate_parser xml of
    Right (profile,version,P,q,modes,fuel,argv,steps,a,rest,saved,reserved,vs,calls,edges) \<Rightarrow>
      (if prolog_call_prefix_check P [LPCGoals [LPCAtom (Fun (LPCUser q) argv)]] steps
       then prolog_call_trace_query xml else None)
    | _ \<Rightarrow> None)"

theorem prolog_call_trace_xml_prefix:
  assumes parsed: "parse_xml_string lpp_call_trace_certificate_parser xml =
    Right (profile,version,P,q,modes,fuel,argv,steps,a,rest,saved,reserved,vs,calls,edges)"
    and claim: "prolog_call_trace_prefix_query xml = Some (Q,q,modes)"
  shows "rtranclp (prolog_call_trace_step snd (\<lambda>p. p \<in> lpp_builtin_signature)
    prolog_ranked_signature prolog_ranked_library Q)
    (prolog_ranked_stack [LPCGoals [LPCAtom (Fun (LPCUser q) argv)]])
    (prolog_ranked_stack (LPCGoals (LPCAtom a#rest)#saved))"
proof -
  let ?s = "[LPCGoals [LPCAtom (Fun (LPCUser q) argv)]]"
  have accepted: "check_lpp_call_trace_xml xml" and input: "cut_ranked_no_input P argv"
    and Q: "Q=cut_rank_program (cut_program_back P)" and rows: "prolog_call_prefix_check P ?s steps"
    using claim parsed by (auto simp: prolog_call_trace_prefix_query_def prolog_call_trace_query_def split: if_splits)
  have shape: "cut_program_shape P" and program: "logic_cut_problem snd Q (q,length modes) modes"
    and args: "list_all prolog_checked_term argv" using input
    by (simp_all add: Q cut_rank_problem cut_ranked_no_input_def prolog_checked_term_def
      cut_control_term_def prolog_checked_term_rank list_all_iff)
  have trace: "lpp_checked_builtin_trace (lpp_machine_no_step fuel P) ?s steps (LPCGoals (LPCAtom a#rest)#saved)"
    using parsed accepted by (simp add: check_lpp_call_trace_xml_def lpp_no_call_trace_check_source_def)
  show ?thesis unfolding Q by (rule prolog_call_checked_prefix[OF trace rows _ shape program[unfolded Q]])
    (simp add: args)
qed

end
