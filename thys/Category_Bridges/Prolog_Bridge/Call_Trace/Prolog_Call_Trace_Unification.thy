theory Prolog_Call_Trace_Unification
  imports Prolog_Call_Trace_Recurrence
begin

lemma call_runtime_global_mgu:
  fixes D :: "('f,string) lp_iterm \<Rightarrow> bool"
  assumes variables: "\<And>x. D (LPIVar x)"
    and constructors: "\<And>f ts. list_all D ts \<Longrightarrow> D (LPIFun f ts)"
    and checked: "lpc_global_mgu [(a,b)] mu"
  shows "lp_runtime_mgu D ((),[lp_ieval a LPIVar]) ((),[lp_ieval b LPIVar])
    (\<lambda>x. lp_ieval (mu x) LPIVar)"
proof (rule lp_runtime_mgu_normalized)
  fix x
  show "D (lp_ieval (mu x) LPIVar)"
    by (rule cut_domain_eval[OF variables constructors])
next
  show "lp_iatom_subst ((), [lp_ieval a LPIVar])
      (\<lambda>x. lp_ieval (mu x) LPIVar) =
    lp_iatom_subst ((), [lp_ieval b LPIVar])
      (\<lambda>x. lp_ieval (mu x) LPIVar)"
    using checked[unfolded lpc_global_mgu_def, THEN conjunct1]
    by (simp add: lp_iatom_subst_def lp_equations_def lp_ieval_subst)
next
  fix u :: "string \<Rightarrow> ('f,string) lp_iterm" and x
  assume eq: "lp_iatom_subst ((), [lp_ieval a LPIVar]) u =
    lp_iatom_subst ((), [lp_ieval b LPIVar]) u"
  have sol: "lp_equations [(a,b)] u"
    using eq by (simp add: lp_iatom_subst_def lp_equations_def lp_ieval_subst)
  show "lp_isubst (lp_ieval (mu x) LPIVar) u = u x"
    using checked sol by (auto simp: lp_ieval_subst lpc_global_mgu_def)
qed

context cut_runtime_domain
begin

lemma call_global_mgu_unify:
  fixes a b :: "('f lp_cut_symbol,string) term"
  assumes checked: "lpc_global_mgu [(a,b)] mu"
  shows "mgu_unify (lp_ieval a LPIVar) (lp_ieval b LPIVar)
    (map (lp_cut_map (\<lambda>t. lp_ieval t LPIVar)) gs)
    (\<lambda>x. lp_ieval (mu x) LPIVar)"
proof -
  let ?s = "\<lambda>x. lp_ieval (mu x) LPIVar"
  have unifies: "lp_isubst (lp_ieval a LPIVar) ?s = lp_isubst (lp_ieval b LPIVar) ?s"
    using checked[unfolded lpc_global_mgu_def, THEN conjunct1]
    by (simp add: lp_equations_def lp_ieval_subst)
  have factor: "\<And>\<tau> :: string \<Rightarrow> ('f lp_cut_symbol,string) lp_iterm.
    lp_isubst (lp_ieval a LPIVar) \<tau> = lp_isubst (lp_ieval b LPIVar) \<tau> \<Longrightarrow>
    (\<lambda>x. lp_isubst (?s x) \<tau>) = \<tau>"
  proof -
    fix \<tau> :: "string \<Rightarrow> ('f lp_cut_symbol,string) lp_iterm"
    assume "lp_isubst (lp_ieval a LPIVar) \<tau> = lp_isubst (lp_ieval b LPIVar) \<tau>"
    then have solution: "lp_equations [(a,b)] \<tau>"
      by (simp add: lp_equations_def lp_ieval_subst)
    show "(\<lambda>x. lp_isubst (?s x) \<tau>) = \<tau>"
      using checked solution by (auto simp: fun_eq_iff lp_ieval_subst lpc_global_mgu_def)
  qed
  have domain: "\<forall>x. D (?s x)"
    by (intro allI; rule cut_domain_eval[OF variables constructors])
  show ?thesis
    unfolding mgu_unify_def
    apply (intro conjI)
      apply (rule unifies)
     apply (rule domain)
    apply (intro allI impI)
    subgoal for \<tau>
      apply (rule exI[of _ \<tau>])
      apply (simp add: lpc_isubst_comp factor map_map o_def lp_cut_map_comp)
      done
    done
qed

lemma call_global_unify_step:
  assumes checked: "lpc_global_mgu [(a,b)] mu"
  shows "(lp_cut_state_eval (LPCGoals (LPCUnify a b#gs)#es) LPIVar,
    lp_cut_state_eval (LPCGoals (map (lp_cut_map (\<lambda>t. t\<cdot>mu)) gs)#es) LPIVar)
    \<in>mgu_source P"
  using mgu_source.unify[OF call_global_mgu_unify[OF checked, of gs]
    call_runtime_global_mgu[OF variables constructors checked],
    of "lp_cut_state_eval es LPIVar" P]
  by (simp add: lp_cut_state_map_def map_map o_def lp_cut_map_comp lp_ieval_finite_subst lp_ieval_subst)

end

end
