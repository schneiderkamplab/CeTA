theory Prolog_Finite_Disequality
  imports Prolog_Finite_Static "Category_Specifications.Prolog_Disequality_Spec"
begin

lemma prolog_finite_disequality_unifier:
  fixes a b :: "(string logic_symbol,string) logic_tree"
  assumes "prolog_match_domain A a" "prolog_match_domain A b"
  shows "Prolog_Disequality_Spec.prolog_unifiable A a b \<longleftrightarrow> (\<exists>s :: string \<Rightarrow> (string lp_cut_symbol,string) lp_iterm.
    lp_isubst (cut_tree a) s = lp_isubst (cut_tree b) s)"
  using prolog_standalone_unifiable_iff[where A=A and a=a and b=b] assms
  unfolding Prolog_Disequality_Spec.prolog_unifiable_def Prolog_Head_Match_Spec.prolog_unifiable_def
    logic_substitution_in_def by blast

lemma prolog_finite_disequality_step:
  assumes edge: "prolog_disequality_step A lpp_disequality_predicate s t"
    and correct: "logic_runtime_state_correct A s" and rational: "list_all logic_rational_choice s"
  shows "(cut_state s,cut_state t) \<in> lpp_atomic_source P lpp_builtin_signature lpp_finite_source_builtin"
proof -
  have nonprobe: "\<not> lpp_probe_name lpp_disequality_predicate" by code_simp
  have ident: "lp_cut_map (\<lambda>t. lp_isubst t LPIVar) g = g" for g by (cases g) simp_all
  from edge show ?thesis
  proof (cases rule: prolog_disequality_step.cases)
    case (success a b gs es)
    have valid: "prolog_match_domain A a" "prolog_match_domain A b" using success correct rational by simp_all
    have builtin: "lpp_finite_source_builtin lpp_disequality_predicate [cut_tree a,cut_tree b] (LPPBuiltinSuccess LPIVar)"
      using success prolog_finite_disequality_unifier[OF valid]
      by (simp add: lpp_finite_source_builtin_def nonprobe lpp_rational_disequality_outcome_def)
    from success lpp_atomic_source.success[where U=lpp_finite_source_builtin, OF builtin, where gs="map cut_igoal gs" and es="cut_state es" and P=P and B=lpp_builtin_signature]
    show ?thesis by (simp add: map_map o_def ident)
  next
    case (failure a b gs)
    have valid: "prolog_match_domain A a" "prolog_match_domain A b" using failure correct rational by simp_all
    have builtin: "lpp_finite_source_builtin lpp_disequality_predicate [cut_tree a,cut_tree b] LPPBuiltinFailure"
      using failure prolog_finite_disequality_unifier[OF valid]
      by (simp add: lpp_finite_source_builtin_def nonprobe lpp_rational_disequality_outcome_def)
    from failure lpp_atomic_source.failure[where U=lpp_finite_source_builtin, OF builtin, where gs="map cut_igoal gs" and es="cut_state t" and P=P and B=lpp_builtin_signature]
    show ?thesis by simp
  qed
qed

lemma prolog_finite_disequality_preserves:
  assumes edge: "prolog_disequality_step A pred s t"
    and correct: "logic_runtime_state_correct A s" and rational: "list_all logic_rational_choice s"
    and closed: "list_all (prolog_static_choice allowed) s"
  shows "logic_runtime_state_correct A t \<and> list_all logic_rational_choice t \<and> list_all (prolog_static_choice allowed) t"
  using edge correct rational closed by (cases rule: prolog_disequality_step.cases) auto

end
