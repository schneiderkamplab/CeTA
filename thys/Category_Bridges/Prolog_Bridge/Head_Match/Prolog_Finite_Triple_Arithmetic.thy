theory Prolog_Finite_Triple_Arithmetic
  imports Prolog_Head_Match "Category_Specifications.Prolog_Integer_Arithmetic_Spec"
begin

lemma prolog_public_finite_operand_error:
  assumes "prolog_finite_operand_error e"
  shows "lpp_finite_instantiation_error (cut_tree e)"
proof -
  obtain t x where tree: "e = logic_embed t" and occ: "logic_subtree (LVar x) e"
    using assms unfolding prolog_finite_operand_error_def logic_finite_def by blast
  have ng: "logic_subtree (LVar x) (logic_embed u) \<Longrightarrow> \<not> lp_seg_ground (cut_tree (logic_embed u))" for u
    by (induct u) (auto simp: logic_subtree_function list_all_iff elim: lp_seg_ground.cases)
  have finite: "lpp_finite_term (cut_tree (logic_embed t))"
    by (simp only: cut_tree_embed; rule lpp_finite_term_eval; rule lpp_finite_term.variable)
  show ?thesis using ng[of t] finite tree occ by (simp add: lpp_finite_instantiation_error_def)
qed

lemma prolog_finite_is_error_step:
  assumes "prolog_is_instantiation_step ''2:is'' s t"
  shows "(cut_state s,cut_state t) \<in> lpp_atomic_source P lpp_builtin_signature lpp_finite_source_builtin"
  using assms
proof (cases rule: prolog_is_instantiation_step.cases)
  case (error e a gs es)
  have outcome: "lpp_finite_is_outcome (cut_tree a) (cut_tree e) LPPBuiltinError"
    using error by (simp add: lpp_finite_is_instantiation_error prolog_public_finite_operand_error)
  have builtin: "lpp_finite_source_builtin ''2:is'' [cut_tree a,cut_tree e] LPPBuiltinError"
    using outcome by (simp add: lpp_finite_source_builtin_def)
  show ?thesis using error lpp_atomic_source.error[where U=lpp_finite_source_builtin, OF builtin, where gs="map cut_igoal gs" and es="cut_state es" and P=P and B=lpp_builtin_signature]
    by simp
qed

theorem prolog_finite_triple_checked_query_with_is_instantiation_errors:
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
  shows "SN_on (({(s,t). prolog_branch_step ''2:;'' ''2:->'' s t \<or> logic_admin s = Some t} \<union>
    ({(s,t). prolog_defined_call lpp_builtin_signature P s t} \<union> ({(s,t). prolog_failed_head A P s t} \<union> ({(s,t). prolog_successful_head A P s t} \<union> ({(s,t). prolog_is_instantiation_step ''2:is'' s t} \<union> other))))) \<union> {(s,t). prolog_undefined_call lpp_builtin_signature P s t})
    {[LogicGoals [LogicAtom (LAtom q (map logic_embed args))]]}"
  by (rule prolog_finite_triple_checked_query_with_undefined_calls[OF assms(1-5)])
    (auto intro: prolog_finite_is_error_step simulate)

end
