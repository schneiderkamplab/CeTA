theory Prolog_Finite_Triple_Calls
  imports Prolog_Finite_Triple_Execution "Category_Specifications.Prolog_Defined_Call_Spec"
begin

lemma prolog_defined_call_step:
  assumes "prolog_defined_call B P s t"
  shows "(cut_state s,cut_state t) \<in> lpp_atomic_source (cut_program P) B U"
  using assms
proof (cases rule: prolog_defined_call.cases)
  case (call f ts m gs es)
  let ?s = "LogicGoals (LogicAtom (LAtom f ts)#gs)#es"
  have fresh: "lp_cut_fresh m (cut_state ?s)" using call by (simp only: cut_fresh)
  have inactive: "\<not> lpp_builtin_active B (cut_state ?s)"
    using call by (auto simp: lpp_builtin_active_def)
  have ordinary: "(cut_state s, cut_state t) \<in> lp_cut_mgu_source (cut_program P)"
    using lp_cut_mgu_source.case_call[where P="cut_program P" and f=f and ts="map cut_tree ts"
      and m=m and gs="map cut_igoal gs" and es="cut_state es"] fresh call
    by (simp add: cut_slice map_map o_def)
  with call inactive show ?thesis by (auto intro: lpp_atomic_source.base)
qed

theorem prolog_finite_triple_checked_query_with_calls:
  fixes args :: "(string logic_symbol,string) fo_term list" and SP :: "string lpp_success_clause list"
    and fallback :: "(string,nat list) lab"
  assumes "tp_spec I" "dpp_spec J"
    "check_lpp_established_finite_triples I J fuel (cut_program P) D Q T roots contexts blocks q modes chain_pred predicates constructors
      D' Q' outs fallback dnames pnames marks filters q' n positions labs proofs"
    "lpp_check_transfer_program T SP receipts"
    "logic_query (logic_symbol_arity A) (LogicUser q) modes (LAtom (LogicUser q) args)"
    and simulate: "\<And>s t. (s,t) \<in> other \<Longrightarrow>
      \<not> lpp_builtin_domain_bad lpp_builtin_signature lpp_finite_source_domain (cut_state s) \<Longrightarrow>
      (cut_state s,cut_state t) \<in> lpp_atomic_source (cut_program P) lpp_builtin_signature lpp_finite_source_builtin"
  shows "SN_on ({(s,t). prolog_branch_step ''2:;'' ''2:->'' s t \<or> logic_admin s = Some t} \<union>
    ({(s,t). prolog_defined_call lpp_builtin_signature P s t} \<union> other))
    {[LogicGoals [LogicAtom (LAtom q (map logic_embed args))]]}"
  by (rule prolog_finite_triple_checked_query[OF assms(1-5)]) (auto intro: prolog_defined_call_step simulate)

end
