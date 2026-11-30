theory TRS_Conditional_Properties_Base
  imports Category_Specifications.TRS_Conditional_Spec_Base
    TRS_Properties
begin

lemma conditional_reach_reflexive:
  "conditional_success R (CReach s s)"
  by (rule conditional_success.derive[OF conditional_inference.reflexive]) simp
end
