theory Prolog_Finite_Triple_Execution
  imports "Category_Prolog_Branch_Bridge.Prolog_Branch_Execution" "Category_LP_Library.LP_Prolog_Finite_Triple_Certificate"
begin

lemma prolog_finite_admin_step:
  assumes "logic_admin s = Some t"
  shows "(cut_state s,cut_state t) \<in> lpp_atomic_source P B U"
proof -
  have edge: "lp_cut_admin (cut_state s) = Some (cut_state t)" by (simp add: cut_admin assms)
  then have "\<not> lpp_builtin_active B (cut_state s)"
    by (auto simp: lpp_builtin_active_def)
  with edge show ?thesis by (blast intro: lpp_atomic_source.base lp_cut_mgu_source.admin)
qed

lemma prolog_finite_triple_transfer:
  assumes sn: "SN_on (lpp_domain_source P lpp_builtin_signature lpp_finite_source_builtin
    lpp_finite_source_domain) {cut_state start}"
    and simulate: "\<And>s t. (s,t) \<in> other \<Longrightarrow>
      \<not> lpp_builtin_domain_bad lpp_builtin_signature lpp_finite_source_domain (cut_state s) \<Longrightarrow>
      (cut_state s,cut_state t) \<in> lpp_atomic_source P lpp_builtin_signature lpp_finite_source_builtin"
  shows "SN_on ({(s,t). prolog_branch_step ''2:;'' ''2:->'' s t \<or> logic_admin s = Some t} \<union> other) {start}"
proof -
  let ?rel = "{(s,t). prolog_branch_step ''2:;'' ''2:->'' s t \<or> logic_admin s = Some t} \<union> other"
  let ?encoded = "map_prod cut_state cut_state ` ?rel"
  have native: "SN_on ?encoded {cut_state start}"
    by (rule lpp_domain_SN_transfer[OF sn[unfolded lpp_domain_source_def]])
      (auto intro: simulate prolog_branch_step_native prolog_finite_admin_step)
  show ?thesis
  proof (rule ccontr)
    assume "\<not> SN_on ?rel {start}"
    then obtain f where init: "f 0 = start" and steps: "\<And>n. (f n,f (Suc n)) \<in> ?rel"
      by (auto simp: SN_on_def)
    have edge: "(cut_state (f n),cut_state (f (Suc n))) \<in> ?encoded" for n
      using imageI[OF steps[of n], of "map_prod cut_state cut_state"] by simp
    have chain: "\<exists>g. g 0 \<in> {cut_state start} \<and> (\<forall>n. (g n,g (Suc n)) \<in> ?encoded)"
      by (rule exI[of _ "cut_state \<circ> f"]) (simp add: init edge)
    with native show False unfolding SN_on_def by blast
  qed
qed

theorem prolog_finite_triple_checked_query:
  fixes args :: "(string logic_symbol,string) fo_term list" and SP :: "string lpp_success_clause list" and fallback :: "(string,nat list) lab"
  assumes "tp_spec I" "dpp_spec J"
    "check_lpp_established_finite_triples I J fuel P D Q T roots contexts blocks q modes chain_pred predicates constructors
      D' Q' outs fallback dnames pnames marks filters q' n positions labs proofs"
    "lpp_check_transfer_program T SP receipts"
    and query: "logic_query (logic_symbol_arity A) (LogicUser q) modes (LAtom (LogicUser q) args)"
    and simulate: "\<And>s t. (s,t) \<in> other \<Longrightarrow>
      \<not> lpp_builtin_domain_bad lpp_builtin_signature lpp_finite_source_domain (cut_state s) \<Longrightarrow>
      (cut_state s,cut_state t) \<in> lpp_atomic_source P lpp_builtin_signature lpp_finite_source_builtin"
  shows "SN_on ({(s,t). prolog_branch_step ''2:;'' ''2:->'' s t \<or> logic_admin s = Some t} \<union> other)
    {[LogicGoals [LogicAtom (LAtom q (map logic_embed args))]]}"
proof (rule prolog_finite_triple_transfer[OF _ simulate])
  have len: "length (map cut_term args) = length modes" using query by (simp add: logic_query_def)
  have gr: "ground (map cut_term args!i)" if "i\<in>set (lpc_positions modes)" for i
    using query that by (auto simp: logic_query_def lpc_positions_def list_all_iff set_zip cut_term_ground; blast)
  show "SN_on (lpp_domain_source P lpp_builtin_signature lpp_finite_source_builtin lpp_finite_source_domain)
    {cut_state [LogicGoals [LogicAtom (LAtom q (map logic_embed args))]]}"
    using check_lpp_established_finite_triples_sound[OF assms(1-4) len gr]
    by (simp add: map_map o_def cut_tree_embed)
qed

end
