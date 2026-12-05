theory Prolog_Finite_Triple_Public_Checker
  imports Prolog_Finite_Numeric "Category_LP_Library.LP_Prolog_Finite_Triple_XML"
    "Category_LP_Cut_NO_Bridge.LP_Cut_Domain_NO_Shape"
begin

definition prolog_finite_triple_public_query where
  "prolog_finite_triple_public_query xml = (case parse_xml_string lpp_established_finite_triples_parser xml of
    Right (profile,N,q,modes,evidence) \<Rightarrow>
      (if check_lpp_established_finite_triples_xml xml \<and> cut_program_shape N
       then Some (cut_program_back N,q,modes) else None)
    | _ \<Rightarrow> None)"

theorem prolog_finite_triple_public_execution:
  fixes args :: "(string logic_symbol,string) fo_term list"
  assumes accepted: "prolog_finite_triple_public_query xml = Some (P,q,modes)"
    and query: "logic_query (logic_symbol_arity A) (LogicUser q) modes (LAtom (LogicUser q) args)"
    and simulate: "\<And>s t. (s,t) \<in> other \<Longrightarrow>
      \<not> lpp_builtin_domain_bad lpp_builtin_signature lpp_finite_source_domain (cut_state s) \<Longrightarrow>
      (cut_state s,cut_state t) \<in> lpp_atomic_source (cut_program P) lpp_builtin_signature lpp_finite_source_builtin"
  shows "SN_on (({(s,t). prolog_branch_step ''2:;'' ''2:->'' s t \<or> logic_admin s = Some t} \<union>
    ({(s,t). prolog_defined_call lpp_builtin_signature P s t} \<union> ({(s,t). prolog_failed_head A P s t} \<union> ({(s,t). prolog_successful_head A P s t} \<union> ({(s,t). prolog_integer_is_step prolog_source_integer_signature ''2:is'' A s t} \<union> ({(s,t). prolog_integer_comparison_step prolog_source_integer_signature prolog_comparison_name s t} \<union> ({(s,t). prolog_assignment_error prolog_source_numeric_signature s t} \<union> ({(s,t). prolog_numeric_step prolog_source_numeric_signature s t} \<union> ({(s,t). prolog_unification_failure A s t} \<union> ({(s,t). prolog_unification_success A s t} \<union> other)))))))))) \<union> {(s,t). prolog_undefined_call lpp_builtin_signature P s t})
    {[LogicGoals [LogicAtom (LAtom q (map logic_embed args))]]}"
proof -
  obtain profile N fuel chain D Q summaries SP receipts contexts roots blocks ep ed
    D' Q' outs fallback dnames pnames marks filters q' n positions labs proofs where
    parsed: "parse_xml_string lpp_established_finite_triples_parser xml = Right
      (profile,N,q,modes,fuel,chain,D,Q,(summaries,SP,receipts),contexts,roots,blocks,ep,ed,
       (D',Q',outs,fallback,dnames,pnames,marks,filters,(q',n,positions),labs,proofs))"
    and ok: "check_lpp_established_finite_triples_xml xml"
    and shape: "cut_program_shape N" and source: "P = cut_program_back N"
    using accepted by (auto simp: prolog_finite_triple_public_query_def split: sum_bot.splits prod.splits if_splits)
  have inverse: "cut_program P = N" unfolding source by (rule cut_program_forward_back[OF shape])
  show ?thesis
    by (rule prolog_finite_triple_checked_query_with_unification[OF tp_rbt_impl dpp_rbt_impl _ _ query simulate])
      (use parsed ok in \<open>auto simp: inverse check_lpp_established_finite_triples_xml_def lpp_check_transfer_contract_def\<close>)
qed

end
