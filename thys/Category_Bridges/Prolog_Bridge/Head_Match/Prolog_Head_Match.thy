theory Prolog_Head_Match
  imports "Category_Prolog_Finite_Triple_Bridge.Prolog_Finite_Triple_Calls"
    "Category_Specifications.Prolog_Head_Match_Spec" "Category_Properties.LP_Rational_Unification"
    "Category_Properties.LP_Arity_Projection"
begin

lemma prolog_rational_common_instance:
  assumes ar: "logic_tree_arity_correct (logic_symbol_arity A) a"
    and br: "logic_tree_arity_correct (logic_symbol_arity A) b"
    and ra: "logic_rational a" and rb: "logic_rational b"
    and eq: "logic_subst s a = logic_subst r b"
  shows "prolog_common_instance A a b"
proof -
  let ?N = "logic_subst s ` {u. logic_subtree u a} \<union> logic_subst r ` {u. logic_subtree u b}"
  let ?p = "logic_finite_projection ?N undefined"
  let ?rank = "logic_arity_project (logic_symbol_arity A) undefined"
  have fin: "finite ?N" using ra rb by (simp add: logic_rational_def)
  have l: "?p (logic_subst s a) = logic_subst (?p \<circ> s) a"
    by (rule logic_finite_projection_subst) auto
  have rr: "?p (logic_subst r b) = logic_subst (?p \<circ> r) b"
    by (rule logic_finite_projection_subst) auto
  have same: "logic_subst (?rank \<circ> (?p \<circ> s)) a = logic_subst (?rank \<circ> (?p \<circ> r)) b"
    using eq l rr by (metis logic_arity_project_subst ar br)
  show ?thesis unfolding prolog_common_instance_def
    by (rule exI[of _ "?rank \<circ> (?p \<circ> s)"], rule exI[of _ "?rank \<circ> (?p \<circ> r)"])
      (simp add: same logic_substitution_in_def logic_arity_project_correct
        logic_arity_project_rational logic_finite_projection_rational[OF fin])
qed

lemma prolog_common_instance_iff:
  fixes a :: "('f logic_symbol,string) logic_tree" and h :: "('f logic_symbol,string) fo_term"
  assumes ar: "logic_tree_arity_correct (logic_symbol_arity A) a" and ra: "logic_rational a"
    and br: "logic_tree_arity_correct (logic_symbol_arity A) (logic_embed h)"
  shows "prolog_common_instance A a (logic_embed h) \<longleftrightarrow> (\<exists>sigma rho :: string \<Rightarrow> ('f lp_cut_symbol,string) lp_iterm.
    lp_isubst (cut_tree a) sigma = lp_ieval (cut_term h) rho)"
proof
  assume "prolog_common_instance A a (logic_embed h)"
  then obtain s r where eq: "logic_subst s a = logic_eval r h" unfolding prolog_common_instance_def by blast
  show "\<exists>sigma rho :: string \<Rightarrow> ('f lp_cut_symbol,string) lp_iterm. lp_isubst (cut_tree a) sigma = lp_ieval (cut_term h) rho"
    by (rule exI[of _ "cut_tree \<circ> s"], rule exI[of _ "cut_tree \<circ> r"])
      (simp only: cut_tree_subst[symmetric] cut_tree_eval[symmetric] eq)
next
  assume "\<exists>sigma rho :: string \<Rightarrow> ('f lp_cut_symbol,string) lp_iterm. lp_isubst (cut_tree a) sigma = lp_ieval (cut_term h) rho"
  then obtain sigma rho :: "string \<Rightarrow> ('f lp_cut_symbol,string) lp_iterm" where eq: "lp_isubst (cut_tree a) sigma = lp_ieval (cut_term h) rho" by blast
  have round: "cut_tree \<circ> (cut_tree_back \<circ> u) = u" for u by (rule ext) simp
  have dec: "logic_subst (cut_tree_back \<circ> sigma) a = logic_eval (cut_tree_back \<circ> rho) h"
    by (subst cut_tree_injective[symmetric]) (simp add: cut_tree_eval cut_tree_subst cut_tree_embed lp_ieval_subst eq o_def)
  show "prolog_common_instance A a (logic_embed h)"
    by (rule prolog_rational_common_instance[OF ar br ra logic_embed_rational dec])
qed

lemma prolog_failed_head_step:
  fixes P :: "('f,string) logic_cut_program"
  assumes "prolog_failed_head A P s t"
  shows "(cut_state s,cut_state t) \<in> lpp_atomic_source (cut_program P) B U"
  using assms
proof (cases rule: prolog_failed_head.cases)
  case (backtrack c h us f ts gs m)
  let ?a = "LFun (LogicUser f) ts"
  let ?b = "SFun (LogicUser h) us"
  have no: "\<not> (\<exists>sigma rho :: string \<Rightarrow> ('f lp_cut_symbol,string) lp_iterm. lp_isubst (cut_tree ?a) sigma = lp_ieval (cut_term ?b) rho)"
    using backtrack prolog_common_instance_iff[where A=A and a="?a" and h="?b"] by blast
  have index: "c < length (cut_program P)" using backtrack by simp
  have native: "(cut_state s,cut_state t) \<in> lp_cut_mgu_source (cut_program P)"
    using lp_cut_mgu_source.backtrack[OF index, where a="cut_tree ?a" and gs="map cut_igoal gs" and m=m and es="cut_state t"]
      backtrack no by (simp add: cut_program_nth)
  with backtrack show ?thesis by (auto simp: lpp_builtin_active_def intro: lpp_atomic_source.base)
qed
theorem prolog_finite_triple_checked_query_with_head_failure:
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
    ({(s,t). prolog_defined_call lpp_builtin_signature P s t} \<union> ({(s,t). prolog_failed_head A P s t} \<union> other)))
    {[LogicGoals [LogicAtom (LAtom q (map logic_embed args))]]}"
  by (rule prolog_finite_triple_checked_query_with_calls[OF assms(1-5)]) (auto intro: prolog_failed_head_step simulate)

end
