theory TRS_Conditional_Operational_Spec
  imports TRS_Conditional_Ordinary_Spec
begin
text \<open>Operational termination excludes infinite branches of ordered proof
attempts. This includes evaluation of conditions that never return. Quantification
is over all goals on arbitrary terms, not only ground terms or successful goals.\<close>
definition trs_conditional_operationally_terminates ::
  "('f,'v) conditional_rule set \<Rightarrow> bool" where
  "trs_conditional_operationally_terminates R \<longleftrightarrow>
    no_infinite_steps (conditional_evaluation_step R)"
end
