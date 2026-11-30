theory TRS_Innermost_Properties
  imports Category_Specifications.TRS_Innermost_Spec
    TRS_Properties
begin

lemma innermost_step_not_normal:
  "innermost_step R s t \<Longrightarrow> \<not> innermost_normal R s"
  unfolding innermost_step_def innermost_normal_def by blast

lemma trs_innermost_nontermination_iff:
  "\<not> trs_innermost_terminates R \<longleftrightarrow>
    (\<exists>ts. \<forall>i. innermost_step R (ts i) (ts (Suc i)))"
  by (simp add: trs_innermost_terminates_def no_infinite_steps_def)
end
