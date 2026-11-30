theory TRS_Context_Sensitive_Examples
  imports TRS_Context_Sensitive_Properties TRS_Standard_Examples
begin
lemma all_contexts_permitted: "permitted_context (\<lambda>_. UNIV) C"
  by (induct C) auto
lemma standard_step_is_full_map:
  "fo_step A R s t \<Longrightarrow> context_sensitive_step (\<lambda>_. UNIV) R s t"
  using all_contexts_permitted unfolding fo_step_def context_sensitive_step_def by blast
lemma frozen_context:
  "permitted_context (\<lambda>_. {}) C \<longleftrightarrow> C = SHole"
  by (cases C) auto
lemma frozen_argument:
  "\<not> context_sensitive_step (\<lambda>_. {})
    {(SFun False [SVar (0::nat)],SVar 0)}
    (SFun True [SFun False [SVar 7]]) (SFun True [SVar 7])"
  by (simp add: context_sensitive_step_def frozen_context)
lemma root_allowed_when_frozen:
  "context_sensitive_step (\<lambda>_. {})
    {(SFun () [SVar (0::nat)],SVar 0)} (SFun () [SVar 7]) (SVar 7)"
  unfolding context_sensitive_step_def
  apply (rule exI[of _ "SFun () [SVar (0::nat)]"], rule exI[of _ "SVar (0::nat)"])
  apply (rule exI[of _ SHole], rule exI[of _ "\<lambda>_. SVar (7::nat)"])
  by simp
lemma csr_below_root_nonground:
  "context_sensitive_step (\<lambda>_. UNIV)
    {(SFun () [SVar (0::nat)],SVar 0)}
    (SFun () [SFun () [SVar 7]]) (SFun () [SVar 7])"
  by (rule standard_step_is_full_map[OF below_root_nonground])
lemma csr_empty: "trs_context_sensitive_terminates mu {}"
  by (simp add: trs_context_sensitive_terminates_def no_infinite_steps_def context_sensitive_step_def)
lemma csr_malformed_instance:
  "context_sensitive_step mu {(SVar (0::nat), SVar 0)} (SFun () []) (SFun () [])"
  unfolding context_sensitive_step_def
  apply (rule exI[of _ "SVar (0::nat)"], rule exI[of _ "SVar (0::nat)"])
  apply (rule exI[of _ SHole], rule exI[of _ "\<lambda>_. SFun () []"])
  by simp

lemma csr_variable_self_loop:
  "\<not> trs_context_sensitive_terminates mu {(SVar (0::nat), SVar 0)}"
proof -
  have step: "context_sensitive_step mu {(SVar (0::nat), SVar 0)} (SVar 0) (SVar 0)"
    unfolding context_sensitive_step_def
    apply (rule exI[of _ "SVar (0::nat)"], rule exI[of _ "SVar (0::nat)"])
    apply (rule exI[of _ SHole], rule exI[of _ "\<lambda>_. SVar (0::nat)"])
    by simp
  have "\<exists>ts. \<forall>i. context_sensitive_step mu {(SVar (0::nat), SVar 0)} (ts i) (ts (Suc i))"
    by (rule exI[of _ "\<lambda>_. SVar (0::nat)"]) (simp add: step)
  then show ?thesis by (simp add: trs_context_sensitive_nontermination_iff)
qed

text \<open>The step relation permits malformed contexts and substitution images;
these examples use the unary signature only to exhibit the distinction.\<close>
lemma csr_malformed_context:
  "\<not> arity_correct unary (SFun () [SVar (7::nat), SFun () [SVar 7]]) \<and>
   context_sensitive_step (\<lambda>_. {1}) {(SFun () [SVar (0::nat)], SVar 0)}
     (SFun () [SVar 7, SFun () [SVar 7]]) (SFun () [SVar 7, SVar 7])"
  apply (intro conjI)
   apply (simp add: unary_def)
  unfolding context_sensitive_step_def
  apply (rule exI[of _ "SFun () [SVar (0::nat)]"], rule exI[of _ "SVar (0::nat)"])
  apply (rule exI[of _ "SMore () [SVar (7::nat)] SHole []"], rule exI[of _ "\<lambda>_. SVar (7::nat)"])
  by simp

lemma csr_extra_variable_target:
  "arity_correct unary (SFun () [SVar (0::nat)]) \<and>
   \<not> arity_correct unary (SFun () []) \<and>
   context_sensitive_step mu {(SFun () [SVar (0::nat)], SVar 1)}
     (SFun () [SVar 0]) (SFun () [])"
  apply (intro conjI)
    apply (simp add: unary_def)
   apply (simp add: unary_def)
  unfolding context_sensitive_step_def
  apply (rule exI[of _ "SFun () [SVar (0::nat)]"], rule exI[of _ "SVar (1::nat)"])
  apply (rule exI[of _ SHole], rule exI[of _ "\<lambda>x. if x = 0 then SVar (0::nat) else SFun () []"])
  by simp

end
