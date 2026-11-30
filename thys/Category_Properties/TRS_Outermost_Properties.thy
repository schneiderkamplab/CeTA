theory TRS_Outermost_Properties
  imports Category_Specifications.TRS_Outermost_Spec
    TRS_Properties
begin

lemma outermost_root_step:
  assumes "(l,r) \<in> R"
  shows "outermost_step R (fo_subst sigma l) (fo_subst sigma r)"
  unfolding outermost_step_def
  apply (rule exI[of _ l], rule exI[of _ r], rule exI[of _ SHole], rule exI[of _ sigma])
  using assms by simp

lemma trs_outermost_nontermination_iff:
  "\<not> trs_outermost_terminates R \<longleftrightarrow>
    (\<exists>ts. \<forall>i. outermost_step R (ts i) (ts (Suc i)))"
  by (simp add: trs_outermost_terminates_def no_infinite_steps_def)
end
