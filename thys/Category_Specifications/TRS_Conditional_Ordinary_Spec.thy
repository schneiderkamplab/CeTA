theory TRS_Conditional_Ordinary_Spec
  imports TRS_Conditional_Spec_Base
begin
text \<open>Ordinary termination excludes infinite sequences of completed
conditional rewrites on arbitrary finite terms, including open terms.\<close>
definition trs_conditional_terminates ::
  "('f,'v) conditional_rule set \<Rightarrow> bool" where
  "trs_conditional_terminates R \<longleftrightarrow> no_infinite_steps (conditional_step R)"
end
