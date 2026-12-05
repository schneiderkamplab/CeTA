theory Prolog_Call_Trace_Renamed
  imports Prolog_Call_Trace_Resolution
begin

lemma call_finite_freshening:
  assumes injective: "inj_on q B"
    and clause: "\<And>t. t\<in>set clause \<Longrightarrow> vars_term t \<subseteq> B"
    and active: "\<And>t. t\<in>set active \<Longrightarrow> vars_term t \<inter> q ` B = {}"
  shows "lp_runtime_freshening q (map (\<lambda>t. lp_ieval t LPIVar) active) clause"
  using assms
  by (auto simp: lp_runtime_freshening_def Let_def image_image inj_on_def; blast)

context cut_runtime_domain
begin

lemma call_attached_global_unify:
  assumes checked: "lpc_global_mgu [(a,b)] mu"
    and fixed: "map (\<lambda>t. t\<cdot>mu) extra = extra"
  shows "(lp_cut_state_eval (lpc_no_attach_finite rest
      ((LPCGoals (LPCUnify a b#gs),payload@extra)#saved)) LPIVar,
    lp_cut_state_eval (lpc_no_attach_finite rest
      ((LPCGoals (map (lp_cut_map (\<lambda>t. t\<cdot>mu)) gs),
        map (\<lambda>t. t\<cdot>mu) payload @ extra)#saved)) LPIVar) \<in> mgu_source P"
  using call_global_unify_step[OF checked, where
    gs="gs @ map (lp_cut_map (\<lambda>t. t\<cdot>lpc_no_return_finite_env (payload@extra))) rest"
    and es="lpc_no_attach_finite rest saved" and P=P]
  by (simp add: lpc_no_attach_finite_def map_map o_def prolog_caller_goal_substitution fixed)

lemma call_attached_renamed_unify:
  assumes checked: "lpc_check_mgu fuel [(a,b)] V images"
    and inverse: "\<And>x. p (p x) = x"
    and outside: "\<And>x. x\<in>\<Union>(vars_term ` set extra) \<Longrightarrow> x\<notin>p ` set V"
  shows "(lp_cut_state_eval (lpc_no_attach_finite rest
    ((LPCGoals (LPCUnify (a\<cdot>(Var \<circ> p)) (b\<cdot>(Var \<circ> p))#
      map (lp_cut_map (\<lambda>t. t\<cdot>(Var \<circ> p))) gs),
      map (\<lambda>t. t\<cdot>(Var \<circ> p)) payload @ extra)#saved)) LPIVar,
    lp_cut_state_eval (lpc_no_attach_finite rest
    ((LPCGoals (map (lp_cut_map (\<lambda>t. (t\<cdot>lpc_mgu_substitution V images)\<cdot>(Var \<circ> p))) gs),
      map (\<lambda>t. (t\<cdot>lpc_mgu_substitution V images)\<cdot>(Var \<circ> p)) payload @ extra)#saved)) LPIVar)
    \<in> mgu_source P"
proof -
  let ?cs = "lpc_conjugate_substitution p (lpc_mgu_substitution V images)"
  have global: "lpc_global_mgu [(a\<cdot>(Var \<circ> p),b\<cdot>(Var \<circ> p))] ?cs"
    using lpc_global_mgu_conjugate[OF lpc_checked_global_mgu[OF checked] inverse]
    by (simp add: lpc_rename_equations_def)
  have lengths: "length V=length images" using checked by (simp add: lpc_check_mgu_def)
  have fixed: "map (\<lambda>t. t\<cdot>?cs) extra = extra"
    by (rule lpc_substitution_fixes_ambient_terms,
      rule lpc_conjugate_substitution_outside[OF inverse lengths], rule outside)
  show ?thesis using call_attached_global_unify[OF global fixed, where
    rest=rest and saved=saved and P=P and gs="map (lp_cut_map (\<lambda>t. t\<cdot>(Var \<circ> p))) gs"
    and payload="map (\<lambda>t. t\<cdot>(Var \<circ> p)) payload"]
    by (simp add: map_map o_def lp_cut_map_comp lpc_conjugate_substitution_apply[OF inverse, unfolded o_def])
qed

lemma call_attached_global_resolve:
  fixes swaps :: "(string \<times> string) list"
  assumes index: "c<length P"
    and checked: "lpc_global_mgu [(a,fst (P!c)\<cdot>(\<lambda>x. Var (q x)))] mu"
    and fresh: "lp_runtime_freshening q
      (map (\<lambda>t. lp_ieval t LPIVar) (a # concat (map lp_cut_terms
        (gs @ map (lp_cut_map (\<lambda>t. t\<cdot>lpc_no_return_finite_env (payload@extra))) rest))))
      (fst (P!c) # concat (map lp_cut_terms (snd (P!c))))"
  defines "s \<equiv> \<lambda>x. mu x \<cdot> (\<lambda>w. Var (lpc_no_permute swaps w))"
  assumes fixed: "map (\<lambda>t. t\<cdot>s) extra = extra"
  shows "(lp_cut_state_eval (lpc_no_attach_finite rest
    ((LPCClause (LPCAtom a#gs) c m,payload@extra)#saved)) LPIVar,
    lp_cut_state_eval (lpc_no_attach_finite rest
    ((LPCGoals (map (lp_cut_bind m (\<lambda>t. t\<cdot>(s \<circ> q))) (snd (P!c)) @
      map (lp_cut_map (\<lambda>t. t\<cdot>s)) gs),map (\<lambda>t. t\<cdot>s) payload @ extra)#saved)) LPIVar)
    \<in> mgu_source P"
  using call_global_resolve_step[OF index checked fresh, where swaps=swaps and
    m=m and es="lpc_no_attach_finite rest saved"]
  by (simp add: s_def[symmetric] lpc_no_attach_finite_def map_map o_def
    prolog_caller_goal_substitution fixed)

end
end
