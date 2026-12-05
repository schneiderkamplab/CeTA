theory Prolog_Call_Trace_Resolution
  imports Prolog_Call_Trace_Unification
begin

context cut_runtime_domain
begin

lemma call_fresh_resolution_output_permutation:
 fixes a :: "('f lp_cut_symbol,string) lp_iterm"
 assumes mgu: "lp_fresh_resolution D a gs h bs sigma rho"
 shows "lp_fresh_resolution D a gs h bs
   (\<lambda>v. lp_isubst (sigma v) (\<lambda>w. LPIVar (lpc_no_permute swaps w)))
   (\<lambda>v. lp_isubst (rho v) (\<lambda>w. LPIVar (lpc_no_permute swaps w)))"
 using mgu
proof (induct swaps arbitrary: sigma rho)
 case Nil then show ?case by simp
next
 case (Cons pair swaps)
 obtain x y where pair: "pair=(x,y)" by (cases pair) auto
 note step = fresh_resolution_output_swap[OF Cons.prems, of x y]
 show ?case using Cons.hyps[OF step]
   by (simp add: pair lpc_isubst_comp)
qed

lemma call_global_fresh_resolution:
  assumes checked: "lpc_global_mgu [(a,h\<cdot>(\<lambda>x. Var (q x)))] mu"
    and fresh: "lp_runtime_freshening q
      (map (\<lambda>t. lp_ieval t LPIVar) (a # concat (map lp_cut_terms gs)))
      (h # concat (map lp_cut_terms bs))"
  shows "lp_fresh_resolution D (lp_ieval a LPIVar)
    (map (lp_cut_map (\<lambda>t. lp_ieval t LPIVar)) gs) h bs
    (\<lambda>x. lp_ieval (mu x) LPIVar) (\<lambda>x. lp_ieval (mu (q x)) LPIVar)"
proof -
  have mgu: "lp_runtime_mgu D ((),[lp_ieval a LPIVar])
    ((),[lp_ieval h (LPIVar \<circ> q)]) (\<lambda>x. lp_ieval (mu x) LPIVar)"
    using call_runtime_global_mgu[OF variables constructors checked]
    by (simp add: lp_ieval_finite_subst o_def)
  show ?thesis unfolding lp_fresh_resolution_def
    by (intro exI[of _ q])
      (use fresh mgu in \<open>simp add: map_map o_def lp_cut_terms_mapped map_concat\<close>)
qed

lemma call_global_resolve_step:
  fixes swaps :: "(string \<times> string) list"
  assumes index: "c<length P"
    and checked: "lpc_global_mgu [(a,fst (P!c)\<cdot>(\<lambda>x. Var (q x)))] mu"
    and fresh: "lp_runtime_freshening q
      (map (\<lambda>t. lp_ieval t LPIVar) (a # concat (map lp_cut_terms gs)))
      (fst (P!c) # concat (map lp_cut_terms (snd (P!c))))"
  defines "s \<equiv> \<lambda>x. mu x \<cdot> (\<lambda>w. Var (lpc_no_permute swaps w))"
  shows "(lp_cut_state_eval (LPCClause (LPCAtom a#gs) c m#es) LPIVar,
    lp_cut_state_eval (LPCGoals (map (lp_cut_bind m (\<lambda>t. t\<cdot>(s \<circ> q))) (snd (P!c))
      @ map (lp_cut_map (\<lambda>t. t\<cdot>s)) gs)#es) LPIVar) \<in> mgu_source P"
proof -
  note permuted = call_fresh_resolution_output_permutation[OF call_global_fresh_resolution[OF checked fresh], of swaps]
  show ?thesis
    using mgu_source.resolve[OF index fresh_resolution_mgu_resolve[OF permuted] permuted,
      of m "lp_cut_state_eval es LPIVar"]
    by (simp add: s_def lp_cut_state_map_def map_map o_def lp_cut_map_comp
      lp_ieval_finite_subst lp_ieval_subst lp_cut_map_bind)
qed

end
end
