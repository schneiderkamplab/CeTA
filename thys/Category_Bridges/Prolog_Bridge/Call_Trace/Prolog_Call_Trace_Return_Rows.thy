theory Prolog_Call_Trace_Return_Rows
  imports Prolog_Call_Trace_Valid_Recurrence
begin

context cut_runtime_domain
begin

lemma call_permutation_rows:
 assumes checked: "lpc_no_return_resolve_permutation fuel P a gs c m saved payload k V images swaps hs result"
   and inverse: "\<And>z. p (p z) = z"
   and safe: "(\<Union>t\<in>set extra. vars_term t) \<inter> p ` lpc_no_resolve_permutation_support P k V swaps = {}"
 shows "(
   lp_cut_state_eval (lpc_no_attach_finite rest
     (lpc_no_rename_rows p extra ((LPCClause (LPCAtom a#gs) c m,payload)#saved))) LPIVar,
   lp_cut_state_eval (lpc_no_attach_finite rest
     (lpc_no_rename_rows p extra ((LPCGoals hs,result)#saved))) LPIVar) \<in> mgu_source P"
proof -
 have index: "c<length P" and lengths: "length V=length images" using checked
   by (auto simp: lpc_no_return_resolve_permutation_def lpc_no_resolve_permutation_def lpc_check_mgu_def)
 have fresh: "vars_term t \<inter> (p \<circ> lp_prefix k) ` lpc_no_program_vars P = {}"
   if "t\<in>set extra" for t
   using safe that by (auto simp: lpc_no_resolve_permutation_support_def)
 have outside: "z\<notin>p ` (set V \<union> lpc_no_permutation_support swaps)"
   if "z\<in>\<Union>(vars_term ` set extra)" for z
   using safe that by (auto simp: lpc_no_resolve_permutation_support_def)
 have fixed: "map (\<lambda>t. (t\<cdot>lpc_conjugate_substitution p (lpc_mgu_substitution V images))\<cdot>
     (\<lambda>v. Var (lpc_no_permute (map (\<lambda>(x,y). (p x,p y)) swaps) v))) extra = extra"
   by (rule lpc_renamed_permutation_fixes_ambient[OF inverse lengths outside])
 note step = call_renamed_permutation_ambient[where rest=rest and extra=extra and saved="lpc_no_rename_rows p extra saved",
   OF checked inverse
   lpc_no_program_head_vars[OF index] lpc_no_program_body_vars[OF index] fresh fixed]
 show ?thesis using step by (simp add: lpc_no_rename_rows_def)
qed

end

lemma call_checked_permutation_rows:
  assumes checked: "lpp_no_return_permutation fuel P k V images swaps ss tt"
    and inverse: "\<And>z. p (p z) = z"
    and safe: "(\<Union>t\<in>set extra. vars_term t) \<inter>
      p ` lpc_no_resolve_permutation_support P k V swaps = {}"
  shows "(lp_cut_state_eval (lpc_no_attach_finite rest (lpc_no_rename_rows p extra ss)) LPIVar,
    lp_cut_state_eval (lpc_no_attach_finite rest (lpc_no_rename_rows p extra tt)) LPIVar)
    \<in> rational_cut.mgu_source P"
  using checked safe
  by (induct fuel P k V images swaps ss tt rule: lpp_no_return_permutation.induct)
    (auto simp: Let_def intro: rational_cut.call_permutation_rows[OF _ inverse])

end
