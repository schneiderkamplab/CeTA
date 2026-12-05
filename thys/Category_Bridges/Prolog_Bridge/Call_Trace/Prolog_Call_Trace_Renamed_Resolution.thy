theory Prolog_Call_Trace_Renamed_Resolution
  imports Prolog_Call_Trace_Renamed
begin

lemma call_plain_resolution_permutation:
  "lpc_no_return_resolve fuel P a gs c m saved payload k V images hs result =
    lpc_no_return_resolve_permutation fuel P a gs c m saved payload k V images [] hs result"
  by (simp add: lpc_no_return_resolve_def lpc_no_return_resolve_permutation_def
    lpc_no_resolve_def lpc_no_resolve_permutation_def o_def)

lemma call_swap_resolution_permutation:
  "lpc_no_return_resolve_swap fuel P a gs c m saved payload k V images x y hs result =
    lpc_no_return_resolve_permutation fuel P a gs c m saved payload k V images [(x,y)] hs result"
  by (simp add: lpc_no_return_resolve_swap_def lpc_no_return_resolve_permutation_def
    lpc_no_resolve_swap_def lpc_no_resolve_permutation_def o_def)

lemma call_template_variables:
  "vars_term (t\<cdot>lpc_no_return_finite_env payload) \<subseteq> \<Union>(vars_term ` set payload)"
  by (auto simp: vars_term_subst lpc_no_return_finite_env_def split: if_splits; meson nth_mem)

lemma call_attachment_fresh:
  assumes injective: "inj_on q B"
    and head: "vars_term h \<subseteq> B"
    and body: "\<forall>g\<in>set bs. \<forall>t\<in>set (lp_cut_terms g). vars_term t \<subseteq> B"
    and atom: "vars_term a \<inter> q ` B = {}"
    and goals: "\<forall>g\<in>set (gs @ map LPCAtom payload). \<forall>t\<in>set (lp_cut_terms g).
      vars_term t \<inter> q ` B = {}"
  shows "lp_runtime_freshening q
    (map (\<lambda>t. lp_ieval t LPIVar) (a # concat (map lp_cut_terms
      (gs @ map (lp_cut_map (\<lambda>t. t\<cdot>lpc_no_return_finite_env payload)) rest))))
    (h # concat (map lp_cut_terms bs))"
proof -
  have plain: "vars_term t \<inter> q ` B = {}" if "g\<in>set gs" "t\<in>set (lp_cut_terms g)" for g t
    using goals that by auto
  have item: "vars_term t \<inter> q ` B = {}" if "t\<in>set payload" for t
  proof -
    have "LPCAtom t \<in> set (gs @ map LPCAtom payload)" using that by simp
    from bspec[OF goals this] show ?thesis by simp
  qed
  have template: "vars_term (t\<cdot>lpc_no_return_finite_env payload) \<inter> q ` B = {}" for t
    using call_template_variables[of t payload] item by blast
  show ?thesis
    apply (rule call_finite_freshening[OF injective])
     using head body apply auto[1]
    using atom plain template by (auto simp: lp_cut_terms_mapped; blast)
qed


context cut_runtime_domain
begin

lemma call_renamed_permutation_ambient:
 fixes P :: "('f,string) lp_cut_program"
 assumes checked: "lpc_no_return_resolve_permutation fuel P a gs c m original_saved payload k V images swaps successor_goals result"
   and inverse: "\<And>x. p (p x) = x"
   and head_vars: "vars_term (fst (P!c)) \<subseteq> B"
   and body_vars: "\<forall>g\<in>set (snd (P!c)). \<forall>t\<in>set (lp_cut_terms g). vars_term t \<subseteq> B"
   and fresh_extra: "\<And>t. t\<in>set extra \<Longrightarrow>
     vars_term t \<inter> (p \<circ> lp_prefix k) ` B = {}"
   and fixed_extra: "map (\<lambda>t.
     (t\<cdot>lpc_conjugate_substitution p (lpc_mgu_substitution V images))\<cdot>
       (\<lambda>v. Var (lpc_no_permute (map (\<lambda>(x,y). (p x,p y)) swaps) v))) extra = extra"
 shows "(
   lp_cut_state_eval (lpc_no_attach_finite rest
     ((LPCClause (LPCAtom (a\<cdot>(Var \<circ> p))#map (lp_cut_map (\<lambda>t. t\<cdot>(Var \<circ> p))) gs) c m,
       map (\<lambda>t. t\<cdot>(Var \<circ> p)) payload @ extra)#saved)) LPIVar,
   lp_cut_state_eval (lpc_no_attach_finite rest
     ((LPCGoals (map (lp_cut_map (\<lambda>t. t\<cdot>(Var \<circ> p))) successor_goals),
       map (\<lambda>t. t\<cdot>(Var \<circ> p)) result @ extra)#saved)) LPIVar) \<in> mgu_source P"
proof -
 let ?s = "lpc_mgu_substitution V images"
 let ?r = "Var \<circ> p"
 let ?q = "p \<circ> lp_prefix k"
 let ?cs = "lpc_conjugate_substitution p ?s"
 have index: "c<length P"
   and short: "\<forall>x\<in>vars_term a. length x<k"
   and goals: "lp_cut_short_goals k (gs @ map LPCAtom payload)"
   and mgu: "lpc_check_mgu fuel [(a,fst (P!c)\<cdot>(Var \<circ> lp_prefix k))] V images"
   and successor: "successor_goals = map (lp_cut_bind m (\<lambda>t. (t\<cdot>(?s \<circ> lp_prefix k))\<cdot>(\<lambda>v. Var (lpc_no_permute swaps v)))) (snd (P!c)) @
      map (lp_cut_map (\<lambda>t. (t\<cdot>?s)\<cdot>(\<lambda>v. Var (lpc_no_permute swaps v)))) gs"
   and result: "result = map (\<lambda>t. (t\<cdot>?s)\<cdot>(\<lambda>v. Var (lpc_no_permute swaps v))) payload"
   using checked by (auto simp: lpc_no_return_resolve_permutation_def lpc_no_resolve_permutation_def lp_cut_short_goals_def o_def)
 have global: "lpc_global_mgu [(a\<cdot>?r,fst (P!c)\<cdot>(Var \<circ> ?q))] ?cs"
   using lpc_global_mgu_conjugate[OF lpc_checked_global_mgu[OF mgu] inverse]
   by (simp only: lpc_rename_fresh_equation)
 have injective: "inj_on ?q B"
 proof (rule inj_onI)
   fix x y assume "x\<in>B" "y\<in>B" and equal: "?q x = ?q y"
   have "lp_prefix k x = lp_prefix k y"
     using arg_cong[OF equal, of p] by (simp add: o_def inverse)
   then show "x=y" by (simp add: lp_prefix_def)
 qed
 have fresh_a: "vars_term (a\<cdot>?r) \<inter> ?q ` B = {}"
   by (rule lpc_short_renamed_fresh[OF inverse short])
 have terms_map: "lp_cut_terms (lp_cut_map f g) = map f (lp_cut_terms g)" for f g
   by (cases g) auto
 have old_fresh: "\<forall>g\<in>set (gs @ map LPCAtom payload). \<forall>t\<in>set (lp_cut_terms g).
   vars_term (t\<cdot>?r) \<inter> ?q ` B = {}"
   by (intro ballI, rule lpc_short_renamed_fresh[OF inverse])
     (use goals in \<open>auto simp: lp_cut_short_goals_def list_all_iff\<close>)
 have fresh_goals: "\<forall>g\<in>set
   (map (lp_cut_map (\<lambda>t. t\<cdot>?r)) gs @
     map LPCAtom (map (\<lambda>t. t\<cdot>?r) payload @ extra)).
   \<forall>t\<in>set (lp_cut_terms g). vars_term t \<inter> ?q ` B = {}"
 proof (intro ballI)
   fix g t
   assume member: "g\<in>set (map (lp_cut_map (\<lambda>t. t\<cdot>?r)) gs @
     map LPCAtom (map (\<lambda>t. t\<cdot>?r) payload @ extra))"
     and term_member: "t\<in>set (lp_cut_terms g)"
   have alternatives: "g\<in>set (map (lp_cut_map (\<lambda>t. t\<cdot>?r)) (gs @ map LPCAtom payload)) \<or>
     g\<in>set (map LPCAtom extra)"
     using member by (auto simp: map_map o_def)
   show "vars_term t \<inter> ?q ` B = {}"
   proof (cases "g\<in>set (map (lp_cut_map (\<lambda>t. t\<cdot>?r)) (gs @ map LPCAtom payload))")
     case True
     then obtain h where h: "h\<in>set (gs @ map LPCAtom payload)" "g=lp_cut_map (\<lambda>t. t\<cdot>?r) h" by (auto simp only: set_map)
     obtain u where u: "u\<in>set (lp_cut_terms h)" "t=u\<cdot>?r"
       using term_member h(2) by (auto simp only: terms_map set_map)
     note fresh_u = bspec[OF bspec[OF old_fresh h(1)] u(1)]
     show ?thesis using fresh_u by (simp only: u(2))
   next
     case False
     have "g\<in>set (map LPCAtom extra)" using alternatives False by blast
     then obtain u where u: "u\<in>set extra" "g=LPCAtom u" by auto
     have "t=u" using term_member u(2) by simp
     then show ?thesis using fresh_extra[OF u(1)] by simp
   qed
 qed
 let ?payload = "map (\<lambda>t. t\<cdot>?r) payload"
 let ?gs = "map (lp_cut_map (\<lambda>t. t\<cdot>?r)) gs"
 let ?swaps = "map (\<lambda>(x,y). (p x,p y)) swaps"
 have fresh: "lp_runtime_freshening ?q
   (map (\<lambda>t. lp_ieval t LPIVar) (a\<cdot>?r # concat (map lp_cut_terms
     (?gs @ map (lp_cut_map (\<lambda>t. t\<cdot>lpc_no_return_finite_env (?payload@extra))) rest))))
   (fst (P!c) # concat (map lp_cut_terms (snd (P!c))))"
   by (rule call_attachment_fresh[OF injective head_vars body_vars fresh_a fresh_goals])
 have global': "lpc_global_mgu [(a\<cdot>?r,fst (P!c)\<cdot>(\<lambda>x. Var (?q x)))] ?cs"
   using global by (simp only: o_def)
 note step = call_attached_global_resolve[where q="?q" and gs="?gs" and payload="?payload" and
   extra=extra and rest=rest and swaps="?swaps" and m=m and saved=saved, OF index global' fresh]
 have composed: "t\<cdot>(\<lambda>x. (f x)\<cdot>g) = (t\<cdot>f)\<cdot>g" for t f g
   by (induct t) (auto intro!: map_cong)
 show ?thesis using step fixed_extra
   by (simp add: composed successor result map_map o_def lp_cut_map_comp lp_cut_map_bind
     lpc_permutation_rename_term[OF inverse, unfolded o_def]
     lpc_conjugate_substitution_apply[OF inverse, unfolded o_def] lpc_conjugate_clause_update[OF inverse, unfolded o_def])
qed


end
end
