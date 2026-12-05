theory Prolog_Call_Trace_Machine_Rows
  imports Prolog_Call_Trace_Library_Rows Prolog_Call_Trace_Probe_Rows Prolog_Call_Trace_Ordinary_Rows
begin

abbreviation call_attached_state where
  "call_attached_state rest p extra ss \<equiv> lpc_no_attach_finite rest (lpc_no_rename_rows p extra ss)"

lemma call_assignment_available:
  "lpp_no_return_is e ss tt \<Longrightarrow> prolog_supported_row P (lpc_no_attach_finite rest ss) (LPPMIs e)"
  by (induct e ss tt rule: lpp_no_return_is.induct) (auto simp: lpc_no_attach_finite_def)

lemma call_compare_available:
  "lpp_no_return_compare l r held ss tt \<Longrightarrow> prolog_supported_row P (lpc_no_attach_finite rest ss) (LPPMCompare l r held)"
  by (induct l r held ss tt rule: lpp_no_return_compare.induct) (auto simp: lpc_no_attach_finite_def)

lemma call_permutation_clear:
  "lpp_no_return_permutation fuel P k V images swaps ss tt \<Longrightarrow>
   lpp_no_clear P (call_attached_state rest p extra ss)"
  by (induct fuel P k V images swaps ss tt rule: lpp_no_return_permutation.induct)
    (auto simp: lpc_no_rename_rows_def lpc_no_attach_finite_def)

lemma call_noninteger_machine_rows:
  fixes P :: "(string,string) lp_cut_program"
  assumes checked: "lpp_no_return_step fuel P reserved ss action tt" and admitted: "\<forall>v. action\<noteq>LPPMInteger v"
    and inverse: "\<And>x. p (p x) = x"
    and safe: "(\<Union>t\<in>set extra. vars_term t) \<inter> p ` lpp_no_return_step_support P ss action = {}"
    and scopes: "lpp_no_action_scope_safe rest action"
    and shape: "cut_program_shape P"
    and problem: "logic_cut_problem snd (cut_rank_program (cut_program_back P)) q modes"
    and src: "list_all prolog_checked_entry (call_attached_state rest p extra ss)"
    and tgt: "list_all prolog_checked_entry (call_attached_state rest p extra tt)"
  shows "prolog_call_trace_step snd (\<lambda>k. k \<in> lpp_builtin_signature) prolog_ranked_signature prolog_ranked_library
    (cut_rank_program (cut_program_back P)) (prolog_ranked_stack (call_attached_state rest p extra ss))
    (prolog_ranked_stack (call_attached_state rest p extra tt))"
proof -
  let ?s = "call_attached_state rest p extra ss"
  let ?t = "call_attached_state rest p extra tt"
  note src_read = conjunct1[OF prolog_checked_stack_read[OF src]]
  note tgt_read = conjunct1[OF prolog_checked_stack_read[OF tgt]]
  note public = prolog_call_supported_step[where q=q and modes=modes, OF _ _ src src_read tgt_read shape problem]
  have assign: "prolog_call_trace_step snd (\<lambda>k. k \<in> lpp_builtin_signature)
      prolog_ranked_signature prolog_ranked_library (cut_rank_program (cut_program_back P))
      (prolog_ranked_stack ?s) (prolog_ranked_stack ?t)"
    if renamed: "lpp_no_return_is e (lpc_no_rename_rows p extra ss) (lpc_no_rename_rows p extra tt)" for e
    by (rule public[OF prolog_attached_assignment[where fuel=fuel, OF renamed]])
      (simp add: call_assignment_available[OF renamed])
  have compare: "prolog_call_trace_step snd (\<lambda>k. k \<in> lpp_builtin_signature)
      prolog_ranked_signature prolog_ranked_library (cut_rank_program (cut_program_back P))
      (prolog_ranked_stack ?s) (prolog_ranked_stack ?t)"
    if renamed: "lpp_no_return_compare l r held (lpc_no_rename_rows p extra ss) (lpc_no_rename_rows p extra tt)" for l r held
    by (rule public[OF prolog_attached_comparison[where fuel=fuel, OF renamed]])
      (simp add: call_compare_available[OF renamed])
  have perm: "prolog_call_trace_step snd (\<lambda>k. k \<in> lpp_builtin_signature)
      prolog_ranked_signature prolog_ranked_library (cut_rank_program (cut_program_back P))
      (prolog_ranked_stack ?s) (prolog_ranked_stack ?t)"
    if step: "lpp_no_return_permutation fuel P k V images swaps ss tt"
    and bounds: "(\<Union>t\<in>set extra. vars_term t) \<inter> p ` lpc_no_resolve_permutation_support P k V swaps = {}"
    for k V images swaps
    by (rule call_ordinary_runtime_step[OF call_checked_permutation_rows[OF step inverse bounds]
      shape problem src prolog_checked_dispatch[OF call_permutation_clear[OF step]]])
  consider (ordinary) a where "action = prolog_ordinary_action a" "lpp_no_return_ordinary_step fuel P reserved ss a tt"
    | (assignment) e where "action = LPPMIs e" "lpp_no_return_is e ss tt"
    | (comparison) l r b where "action = LPPMCompare l r b" "lpp_no_return_compare l r b ss tt"
    | (probe) m n where "action = LPPMProbe m n" "lpp_no_return_probe m n ss tt"
    | (list) b where "action = LPPMList b" "lpp_no_return_list fuel b ss tt"
    | (permutation) k V images swaps where "action = LPPMResolvePermute k V images swaps"
        "lpp_no_return_permutation fuel P k V images swaps ss tt"
    using checked admitted by (induct fuel P reserved ss action tt rule: lpp_no_return_step.induct) auto
  then show ?thesis
  proof cases
    case (ordinary a)
    show ?thesis by (rule call_public_ordinary_rows[OF ordinary(2) inverse _ _ shape problem src])
      (use safe scopes in \<open>simp_all only: ordinary(1) lpp_no_return_step_support.simps
         lpp_no_action_scope_safe.simps lpc_no_return_rename_safe_def\<close>)
  next
    case (assignment e)
    show ?thesis by (rule assign[OF call_renamed_assignment[OF assignment(2) inverse]])
      (use safe in \<open>simp only: assignment(1) lpp_no_return_step_support.simps\<close>)
  next
    case comparison show ?thesis by (rule compare[OF lpp_no_return_compare_renamed[OF comparison(2)]])
  next
    case (probe m n)
    show ?thesis by (rule prolog_checked_plain_probe[OF call_attached_probe[OF lpp_no_return_probe_renamed[OF probe(2)]] src_read tgt_read])
      (use scopes probe(1) in auto)
  next
    case list show ?thesis by (rule call_attached_renamed_list[OF list(2)])
  next
    case permutation show ?thesis by (rule perm[OF permutation(2)]) (use safe in \<open>simp only: permutation(1) lpp_no_return_step_support.simps\<close>)
  qed
qed

end
