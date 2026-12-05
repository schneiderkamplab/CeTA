theory Prolog_Call_Trace_Ordinary_Rows
  imports Prolog_Call_Trace_Return_Rows
begin

context cut_runtime_domain
begin

lemma call_unify_rows:
 assumes checked: "lpc_check_mgu fuel [(a,b)] V images"
   and inverse: "\<And>x. p (p x) = x"
   and safe: "lpc_no_return_rename_safe P p extra (LPCNOUnify V images)"
 shows "(
   lp_cut_state_eval (lpc_no_attach_finite rest
     (lpc_no_rename_rows p extra ((LPCGoals (LPCUnify a b#gs),payload)#saved))) LPIVar,
   lp_cut_state_eval (lpc_no_attach_finite rest
     (lpc_no_rename_rows p extra
       ((LPCGoals (map (lp_cut_map (\<lambda>t. t\<cdot>lpc_mgu_substitution V images)) gs),
         map (\<lambda>t. t\<cdot>lpc_mgu_substitution V images) payload)#saved))) LPIVar) \<in> mgu_source P"
proof -
 have outside: "x\<notin>p ` set V" if "x\<in>\<Union>(vars_term ` set extra)" for x
   by (rule lpc_no_return_rename_safe_subset[OF safe _ that]) simp
 note step = call_attached_renamed_unify[where P=P and rest=rest and gs=gs and payload=payload
   and extra=extra and saved="lpc_no_rename_rows p extra saved", OF checked inverse outside]
 show ?thesis using step by (simp add: lpc_no_rename_rows_def map_map o_def lp_cut_map_comp)
qed

lemma call_case_rows:
 assumes fresh: "lp_cut_fresh m (LPCGoals (LPCAtom (Fun (LPCUser f) call_args)#gs)#map fst saved)"
   and separated: "m\<notin>lpc_rest_scopes rest"
 shows "(
   lp_cut_state_eval (lpc_no_attach_finite rest
     (lpc_no_rename_rows p extra ((LPCGoals (LPCAtom (Fun (LPCUser f) call_args)#gs),payload)#saved))) LPIVar,
   lp_cut_state_eval (lpc_no_attach_finite rest
     (lpc_no_rename_rows p extra
       (map (\<lambda>c. (LPCClause (LPCAtom (Fun (LPCUser f) call_args)#gs) c m,payload))
         (lp_cut_slice P (LPCUser f) (length call_args)) @ (LPCBarrier m,payload)#saved))) LPIVar) \<in> mgu_source P"
proof -
 let ?r = "\<lambda>t. t\<cdot>(Var \<circ> p)"
 have renamed_fresh: "lp_cut_fresh m
   (LPCGoals (LPCAtom (Fun (LPCUser f) (map ?r call_args))#map (lp_cut_map ?r) gs)#
     map fst (lpc_no_rename_rows p extra saved))"
   using fresh by (simp add: lpc_no_rename_rows_erases lp_cut_state_map_def lp_cut_fresh_def)
 note step = call_attach_finite_allocation[where P=P and payload="map ?r payload @ extra", OF renamed_fresh separated]
 show ?thesis using no_case_sound[OF step] by (simp add: lpc_no_attach_finite_def lpc_no_rename_rows_def map_map o_def)
qed

lemma call_backtrack_rows:
 assumes index: "c<length P" and clash: "lp_cut_check_clash fuel k a (fst (P!c))"
 shows "(
   lp_cut_state_eval (lpc_no_attach_finite rest
     (lpc_no_rename_rows p extra ((LPCClause (LPCAtom a#gs) c m,payload)#saved))) LPIVar,
   lp_cut_state_eval (lpc_no_attach_finite rest (lpc_no_rename_rows p extra saved)) LPIVar) \<in> mgu_source P"
 using call_renamed_backtrack[where p=p and rest=rest and gs=gs
   and payload="map (\<lambda>t. t\<cdot>(Var \<circ> p)) payload @ extra"
   and saved="lpc_no_rename_rows p extra saved", OF index clash]
 by (simp add: lpc_no_rename_rows_def)

lemma call_unify_fail_rows:
 assumes failure: "lp_cut_check_equality fuel a b LPCAlwaysFailure"
 shows "(
   lp_cut_state_eval (lpc_no_attach_finite rest
     (lpc_no_rename_rows p extra ((LPCGoals (LPCUnify a b#gs),payload)#saved))) LPIVar,
   lp_cut_state_eval (lpc_no_attach_finite rest (lpc_no_rename_rows p extra saved)) LPIVar) \<in> mgu_source P"
 using call_renamed_unify_failure[where p=p and rest=rest and gs=gs and P=P
   and payload="map (\<lambda>t. t\<cdot>(Var \<circ> p)) payload @ extra"
   and saved="lpc_no_rename_rows p extra saved", OF failure]
 by (simp add: lpc_no_rename_rows_def)

lemma call_admin_rows:
  assumes checked: "lpc_return_admin ss=Some (None,tt)"
  shows "(lp_cut_state_eval (lpc_no_attach_finite rest (lpc_no_rename_rows p extra ss)) LPIVar,
    lp_cut_state_eval (lpc_no_attach_finite rest (lpc_no_rename_rows p extra tt)) LPIVar) \<in> mgu_source P"
proof -
  have "lpc_return_admin (lpc_no_rename_rows p extra ss)=Some (None,lpc_no_rename_rows p extra tt)"
    by (simp add: lpc_no_rename_rows_def lpc_return_admin_map checked)
  then show ?thesis by (rule no_admin_sound[OF call_attach_finite_admin])
qed

lemma call_plain_resolve_rows:
  assumes checked: "lpc_no_return_resolve fuel P a gs c m saved payload k V images hs result"
    and inverse: "\<And>x. p (p x) = x"
    and safe: "lpc_no_return_rename_safe P p extra (LPCNOResolve k V images)"
  shows "(lp_cut_state_eval (lpc_no_attach_finite rest
    (lpc_no_rename_rows p extra ((LPCClause (LPCAtom a#gs) c m,payload)#saved))) LPIVar,
    lp_cut_state_eval (lpc_no_attach_finite rest
    (lpc_no_rename_rows p extra ((LPCGoals hs,result)#saved))) LPIVar) \<in> mgu_source P"
  by (rule call_permutation_rows[where swaps="[]" and k=k and V=V and images=images and fuel=fuel,
      OF checked[unfolded call_plain_resolution_permutation] inverse])
    (use safe in \<open>simp add: lpc_no_return_rename_safe_def lpc_no_resolve_permutation_support_def
      lpc_no_permutation_support_def\<close>)

lemma call_swap_resolve_rows:
  assumes checked: "lpc_no_return_resolve_swap fuel P a gs c m saved payload k V images x y hs result"
    and inverse: "\<And>x. p (p x) = x"
    and safe: "lpc_no_return_rename_safe P p extra (LPCNOResolveSwap k V images x y)"
  shows "(lp_cut_state_eval (lpc_no_attach_finite rest
    (lpc_no_rename_rows p extra ((LPCClause (LPCAtom a#gs) c m,payload)#saved))) LPIVar,
    lp_cut_state_eval (lpc_no_attach_finite rest
    (lpc_no_rename_rows p extra ((LPCGoals hs,result)#saved))) LPIVar) \<in> mgu_source P"
  by (rule call_permutation_rows[where swaps="[(x,y)]" and k=k and V=V and images=images and fuel=fuel,
      OF checked[unfolded call_swap_resolution_permutation] inverse])
    (use safe in \<open>simp add: lpc_no_return_rename_safe_def lpc_no_resolve_permutation_support_def
      lpc_no_permutation_support_def\<close>)

lemma call_ordinary_rows:
  assumes checked: "lpc_no_return_step fuel P reserved ss action tt"
    and inverse: "\<And>x. p (p x) = x"
    and safe: "lpc_no_return_rename_safe P p extra action"
    and scopes: "lpc_no_action_scope_safe rest action"
  shows "(lp_cut_state_eval (lpc_no_attach_finite rest (lpc_no_rename_rows p extra ss)) LPIVar,
    lp_cut_state_eval (lpc_no_attach_finite rest (lpc_no_rename_rows p extra tt)) LPIVar) \<in> mgu_source P"
  using checked safe scopes
  by (induct fuel P reserved ss action tt rule: lpc_no_return_step.induct)
    (auto simp: Let_def intro: call_admin_rows call_case_rows call_plain_resolve_rows[OF _ inverse]
      call_swap_resolve_rows[OF _ inverse] call_unify_rows[OF _ inverse] call_backtrack_rows call_unify_fail_rows)

end
lemma call_atom_clear_tails:
  "lpp_no_clear P (LPCGoals (LPCAtom a#gs)#es) = lpp_no_clear P (LPCGoals (LPCAtom a#hs)#fs)"
proof (cases a)
  case (Var x) then show ?thesis by simp
next
  case (Fun f ts) then show ?thesis by (cases f; simp)
qed

lemma call_attached_clear:
  assumes active: "lpc_prefix_active ss" and clear: "lpp_no_clear P (map fst ss)"
  shows "lpp_no_clear P (lpc_no_attach_finite rest ss)"
  using active clear
proof (cases ss rule: lpc_prefix_active.cases)
  case (2 gs env tail)
  then obtain g hs where gs: "gs=g#hs" using active by (cases gs) auto
  show ?thesis using clear 2 gs
    by (cases g) (auto simp: lpc_no_attach_finite_def dest: iffD1[OF call_atom_clear_tails])
qed (auto simp: lpc_no_attach_finite_def)

lemma call_public_ordinary_rows:
  assumes checked: "lpp_no_return_ordinary_step fuel P reserved ss action tt"
    and inverse: "\<And>x. p (p x) = x"
    and safe: "lpc_no_return_rename_safe P p extra action"
    and scopes: "lpc_no_action_scope_safe rest action"
    and shape: "cut_program_shape P"
    and problem: "logic_cut_problem snd (cut_rank_program (cut_program_back P)) q modes"
    and src: "list_all prolog_checked_entry (lpc_no_attach_finite rest (lpc_no_rename_rows p extra ss))"
  shows "prolog_call_trace_step snd (\<lambda>k. k \<in> lpp_builtin_signature) sig L (cut_rank_program (cut_program_back P))
    (prolog_ranked_stack (lpc_no_attach_finite rest (lpc_no_rename_rows p extra ss)))
    (prolog_ranked_stack (lpc_no_attach_finite rest (lpc_no_rename_rows p extra tt)))"
proof -
  have move: "lpc_no_return_step fuel P reserved ss action tt" and active: "lpc_prefix_active ss"
    and clear: "lpp_no_clear P (map fst ss)" using checked by (simp_all add: lpp_no_return_ordinary_step_def)
  have dispatch: "lpp_no_clear P (lpc_no_attach_finite rest (lpc_no_rename_rows p extra ss))"
    by (rule call_attached_clear) (simp_all add: lpc_no_rename_rows_active lpp_no_rename_rows_clear active clear)
  show ?thesis by (rule call_ordinary_runtime_step[OF rational_cut.call_ordinary_rows[OF move inverse safe scopes]
    shape problem src prolog_checked_dispatch[OF dispatch]])
qed

end
