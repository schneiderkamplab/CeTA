theory Prolog_Disequality_Spec
  imports Prolog_Dispatch_Spec
begin

text \<open>Prolog disequality tests unifiability without binding either operand.\<close>

definition prolog_unifiable where
  "prolog_unifiable A a b \<longleftrightarrow> (\<exists>s. logic_substitution_in
    (\<lambda>t. logic_rational t \<and> logic_tree_arity_correct (logic_symbol_arity A) t) s \<and>
    logic_subst s a = logic_subst s b)"

inductive prolog_disequality_step where
  success: "\<not> prolog_unifiable A a b \<Longrightarrow> prolog_disequality_step A p
    (LogicGoals (LogicAtom (LAtom p [a,b]) # gs) # es) (LogicGoals gs # es)"
| failure: "prolog_unifiable A a b \<Longrightarrow> prolog_disequality_step A p
    (LogicGoals (LogicAtom (LAtom p [a,b]) # gs) # es) es"

end
