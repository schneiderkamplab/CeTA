theory Prolog_Static_SEG_Public_Checker
  imports "Category_Prolog_Static_Properties.Prolog_Static_Dispatch"
    "Category_LP_Cut_Triple_Segment_Bridge.LP_Cut_Domain_SEG_Triple_Checker"
    "Category_LP_Library.LP_Prolog_Static_XML"
begin

definition prolog_static_child_query where
  "prolog_static_child_query xml = (case parse_xml_string lpc_seg_triples_parser xml of
    Right (P,q,modes,child_proof_data)
    \<Rightarrow> (if check_lpc_ranked_seg_triples_xml xml then Some (P,q,modes) else None)
    | _ \<Rightarrow> None)"

lemma prolog_static_child_rational:
  assumes claim: "prolog_static_child_query xml = Some (P,q,modes)"
  shows "lp_cut_rational_terminates snd (cut_rank_program (cut_program_back P)) (q,length modes) modes"
proof -
  obtain fuel pred D Q roots blocks ep ed D' Q' outs fallback dnames pnames marks filters q' n pos labs proofs where
    parsed: "parse_xml_string lpc_seg_triples_parser xml = Right
      (P,q,modes,fuel,pred,D,Q,roots,blocks,ep,ed,(D',Q',outs,fallback,dnames,pnames,marks,filters,(q',n,pos),labs,proofs))"
    and checked: "check_lpc_ranked_seg_triples_xml xml"
    using claim by (auto simp: prolog_static_child_query_def split: sum_bot.splits prod.splits if_splits)
  show ?thesis by (rule lp_cut_seg_triples_rational_yes[OF parsed checked])
qed

definition prolog_static_public_query where
  "prolog_static_public_query parent child = (case parse_xml_string lpp_static_parser parent of
    Right (profile,sigs,P,q,modes,raw) \<Rightarrow>
      (let Q = cut_rank_program (cut_program_back P); ordinary = (\<lambda>k. k\<notin>lpp_builtin_signature) in
       if check_lpp_static_xml parent \<and> prolog_static_child_query child = Some (P,q,modes) \<and>
         ordinary (q,length modes) \<and> list_all (\<lambda>cl. list_all (prolog_static_goal ordinary) (snd cl)) Q
       then Some (Q,q,modes) else None)
    | _ \<Rightarrow> None)"

theorem prolog_static_public_verdict:
  assumes claim: "prolog_static_public_query parent child = Some (Q,q,modes)"
  shows "prolog_dispatch_terminates snd (\<lambda>f. f\<in>lpp_builtin_signature) builtin Q (q,length modes) modes"
proof -
  obtain P where source: "Q = cut_rank_program (cut_program_back P)"
    and checked: "prolog_static_child_query child = Some (P,q,modes)"
    and ordinary: "(q,length modes)\<notin>lpp_builtin_signature"
    and program: "list_all (\<lambda>cl. list_all (prolog_static_goal (\<lambda>k. k\<notin>lpp_builtin_signature)) (snd cl)) Q"
    using claim by (auto simp: prolog_static_public_query_def Let_def split: sum_bot.splits prod.splits if_splits)
  have cut: "lp_cut_rational_terminates snd Q (q,length modes) modes" unfolding source
    by (rule prolog_static_child_rational[OF checked])
  show ?thesis by (rule prolog_static_termination_of_cut[where allowed="\<lambda>k. k\<notin>lpp_builtin_signature", OF _ ordinary _ cut])
    (use program in \<open>auto simp: list_all_iff\<close>)
qed

end
