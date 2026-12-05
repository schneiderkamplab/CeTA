theory Prolog_Call_Trace_Public_Checker
  imports Prolog_Call_Trace_Checked_Edge
begin

definition prolog_call_trace_public_query where
  "prolog_call_trace_public_query xml = (case parse_xml_string lpp_call_trace_certificate_parser xml of
    Right (profile,version,P,q,modes,fuel,argv,steps,a,rest,saved,reserved,vs,calls,edges) \<Rightarrow>
      (if list_all prolog_checked_goal rest \<and> list_all prolog_checked_entry saved \<and>
        call_checked_edge_shapes vs edges \<and> list_all (\<lambda>edge. list_all (call_public_action \<circ> fst) (snd edge)) edges
       then prolog_call_trace_prefix_query xml else None)
    | _ \<Rightarrow> None)"

theorem prolog_call_trace_public_nontermination:
  assumes parsed: "parse_xml_string lpp_call_trace_certificate_parser xml =
    Right (profile,version,P,q,modes,fuel,argv,steps,a,rest,saved,reserved,vs,calls,edges)"
    and claim: "prolog_call_trace_public_query xml = Some (Q,q,modes)"
  shows "\<not> prolog_call_trace_terminates snd (\<lambda>k. k \<in> lpp_builtin_signature)
    prolog_ranked_signature prolog_ranked_library Q (q,length modes) modes"
proof -
  have prefix: "prolog_call_trace_prefix_query xml = Some (Q,q,modes)"
    and caller: "list_all prolog_checked_goal rest \<and> list_all prolog_checked_entry saved"
    and edges: "call_checked_edge_shapes vs edges"
    and acts: "list_all (\<lambda>edge. list_all (call_public_action \<circ> fst) (snd edge)) edges"
    using claim parsed by (auto simp: prolog_call_trace_public_query_def split: if_splits)
  have accepted: "check_lpp_call_trace_xml xml" and input: "cut_ranked_no_input P argv"
    and Q: "Q=cut_rank_program (cut_program_back P)"
    using prefix parsed by (auto simp: prolog_call_trace_prefix_query_def prolog_call_trace_query_def split: if_splits)
  have checked: "lpp_no_call_trace_check fuel P reserved vs calls edges a"
    using parsed accepted by (simp add: check_lpp_call_trace_xml_def lpp_no_call_trace_check_source_def)
  have distinct: "distinct vs" and cover: "\<forall>b\<in>set calls. vars_term b \<subseteq> set vs"
    using checked by (simp_all add: lpp_no_call_trace_check_def list_all_iff)
  have shape: "cut_program_shape P" and program: "logic_cut_problem snd (cut_rank_program (cut_program_back P)) (q,length modes) modes"
    using input by (simp_all add: cut_rank_problem cut_ranked_no_input_def)
  let ?valid = "\<lambda>(b::string lpc_term) (gs::string lpc_term lp_cut_goal list) (es::string lpc_state). list_all prolog_checked_goal gs \<and> list_all prolog_checked_entry es"
  have closed: "\<exists>C. prolog_recurrent_call_stack a rest saved \<in> C \<and>
    (\<forall>x\<in>C. \<exists>y\<in>C. tranclp (call_public_step P) x y)"
  proof (rule prolog_checked_valid_call_family[where valid="?valid", OF checked caller])
    fix b c rows pending payload frames gs es
    assume valid: "?valid b gs es" and row: "(b,rows)\<in>set edges" and b: "b\<in>set calls" and c: "c\<in>set calls"
      and trace: "lpp_no_return_trace fuel P reserved [(LPCGoals [LPCAtom b],map Var vs)] rows
        ((LPCGoals (LPCAtom c#pending),payload)#frames)"
      and bounds: "lpp_no_return_boundaries [(LPCGoals [LPCAtom b],map Var vs)] rows" and progress: "rows\<noteq>[]"
    have actions: "\<forall>act\<in>set (map fst rows). call_public_action act"
      using acts[unfolded list_all_iff, THEN bspec, OF row] by auto
    note shapes = call_edge_row_shapes[OF edges row]
    show "\<exists>hs fs. ?valid c hs fs \<and> tranclp (call_public_step P) (prolog_recurrent_call_stack b gs es)
       (prolog_recurrent_call_stack c hs fs)"
      using call_checked_edge_repeat[OF trace bounds progress distinct bspec[OF cover b] bspec[OF cover c]
        shape program actions conjunct1[OF shapes] conjunct2[OF shapes] conjunct1[OF valid] conjunct2[OF valid]] by blast
  qed
  obtain C where member: "prolog_recurrent_call_stack a rest saved \<in> C"
    and repeats: "\<And>x. x\<in>C \<Longrightarrow> \<exists>y\<in>C. tranclp (call_public_step P) x y" using closed by blast
  have arity: "length argv = length modes" using parsed accepted
    by (simp add: check_lpp_call_trace_xml_def lpp_no_call_trace_check_source_def)
  have reach: "rtranclp (call_public_step P)
      [LogicGoals [LogicAtom (LAtom (q,length modes) (map logic_embed (map prolog_public_term argv)))]]
      (prolog_recurrent_call_stack a rest saved)"
    using prolog_call_trace_xml_prefix[OF parsed prefix] input arity
    by (simp add: Q cut_ranked_no_input_def lp_cut_state_map_def cut_rank_runtime_atom_def
      prolog_ranked_term_image map_map o_def)
  show ?thesis unfolding Q by (rule prolog_call_trace_public_recurrence[OF prolog_call_trace_checked_query[OF parsed accepted input]
    reach member repeats])
qed

corollary prolog_call_trace_verdict:
  assumes claim: "prolog_call_trace_public_query xml = Some (Q,q,modes)"
  shows "\<not> prolog_call_trace_terminates snd (\<lambda>k. k \<in> lpp_builtin_signature)
    prolog_ranked_signature prolog_ranked_library Q (q,length modes) modes"
proof -
  obtain profile version P p ms fuel argv steps a rest saved reserved vs calls edges where parsed:
    "parse_xml_string lpp_call_trace_certificate_parser xml =
      Right (profile,version,P,p,ms,fuel,argv,steps,a,rest,saved,reserved,vs,calls,edges)"
    using claim by (auto simp: prolog_call_trace_public_query_def split: sum_bot.splits prod.splits if_splits)
  have "p=q" "ms=modes" using claim parsed
    by (auto simp: prolog_call_trace_public_query_def prolog_call_trace_prefix_query_def prolog_call_trace_query_def split: if_splits)
  then show ?thesis using prolog_call_trace_public_nontermination[OF _ claim] parsed by blast
qed

end
