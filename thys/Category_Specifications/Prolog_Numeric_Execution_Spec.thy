theory Prolog_Numeric_Execution_Spec
  imports Prolog_Arithmetic_Spec LP_Cut_Spec_Base
begin

record 'f prolog_numeric_signature =
  prolog_literal_symbol :: "prolog_scalar \<Rightarrow> 'f"
  prolog_operator_symbol :: "prolog_operator \<Rightarrow> 'f"
  prolog_assignment_symbol :: "'f"
  prolog_comparison_symbol :: "prolog_comparison \<Rightarrow> 'f"

fun prolog_expression_source where
  "prolog_expression_source S (PrologLiteral v) = SFun (LogicUser (prolog_literal_symbol S v)) []"
| "prolog_expression_source S (PrologBinary opr a b) = SFun (LogicUser (prolog_operator_symbol S opr))
    [prolog_expression_source S a, prolog_expression_source S b]"

inductive prolog_numeric_step where
  compare: "prolog_numeric_compare cmp x y = Some held \<Longrightarrow> prolog_evaluate a = Some x \<Longrightarrow>
    prolog_evaluate b = Some y \<Longrightarrow> prolog_numeric_step S
      (LogicGoals (LogicAtom (LAtom (prolog_comparison_symbol S cmp)
        [logic_embed (prolog_expression_source S a),logic_embed (prolog_expression_source S b)]) # gs) # es)
      (if held then LogicGoals gs # es else es)"
| assign_var: "prolog_evaluate e = Some v \<Longrightarrow> prolog_numeric_step S
    (LogicGoals (LogicAtom (LAtom (prolog_assignment_symbol S)
      [LVar x,logic_embed (prolog_expression_source S e)]) # gs) # es)
    (LogicGoals (map (logic_goal_map (logic_subst (\<lambda>y.
      if y=x then logic_embed (prolog_expression_source S (PrologLiteral v)) else LVar y))) gs) # es)"
| assign_equal: "prolog_evaluate e = Some v \<Longrightarrow> prolog_numeric_step S
    (LogicGoals (LogicAtom (LAtom (prolog_assignment_symbol S)
      [logic_embed (prolog_expression_source S (PrologLiteral v)),logic_embed (prolog_expression_source S e)]) # gs) # es)
    (LogicGoals gs # es)"
| assign_fail: "prolog_evaluate e = Some v \<Longrightarrow> LFun f args \<noteq> logic_embed (prolog_expression_source S (PrologLiteral v)) \<Longrightarrow>
    prolog_numeric_step S (LogicGoals (LogicAtom (LAtom (prolog_assignment_symbol S)
      [LFun f args,logic_embed (prolog_expression_source S e)]) # gs) # es) es"

inductive prolog_assignment_error where
  evaluation: "prolog_evaluate e = None \<Longrightarrow> prolog_assignment_error S
    (LogicGoals (LogicAtom (LAtom (prolog_assignment_symbol S)
      [a,logic_embed (prolog_expression_source S e)]) # gs) # es) []"

end
