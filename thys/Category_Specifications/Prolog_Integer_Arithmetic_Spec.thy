theory Prolog_Integer_Arithmetic_Spec
  imports LP_Cut_Spec_Base Prolog_Binary64_Spec
begin

record 'f prolog_integer_signature =
  prolog_integer_literal :: "int \<Rightarrow> 'f"
  prolog_integer_positive :: "'f"
  prolog_integer_negate :: "'f"
  prolog_integer_add :: "'f"
  prolog_integer_subtract :: "'f"
  prolog_integer_multiply :: "'f"
  prolog_integer_divide :: "'f"
  prolog_integer_modulo :: "'f"

inductive prolog_integer_evaluates where
  literal: "prolog_integer_evaluates S (LFun (LogicUser (prolog_integer_literal S n)) []) n"
| positive: "prolog_integer_evaluates S a n \<Longrightarrow>
    prolog_integer_evaluates S (LFun (LogicUser (prolog_integer_positive S)) [a]) n"
| negate: "prolog_integer_evaluates S a n \<Longrightarrow>
    prolog_integer_evaluates S (LFun (LogicUser (prolog_integer_negate S)) [a]) (-n)"
| add: "prolog_integer_evaluates S a n \<Longrightarrow> prolog_integer_evaluates S b m \<Longrightarrow>
    prolog_integer_evaluates S (LFun (LogicUser (prolog_integer_add S)) [a,b]) (n+m)"
| subtract: "prolog_integer_evaluates S a n \<Longrightarrow> prolog_integer_evaluates S b m \<Longrightarrow>
    prolog_integer_evaluates S (LFun (LogicUser (prolog_integer_subtract S)) [a,b]) (n-m)"
| multiply: "prolog_integer_evaluates S a n \<Longrightarrow> prolog_integer_evaluates S b m \<Longrightarrow>
    prolog_integer_evaluates S (LFun (LogicUser (prolog_integer_multiply S)) [a,b]) (n*m)"
| divide: "prolog_integer_evaluates S a n \<Longrightarrow> prolog_integer_evaluates S b m \<Longrightarrow> m \<noteq> 0 \<Longrightarrow>
    prolog_integer_evaluates S (LFun (LogicUser (prolog_integer_divide S)) [a,b]) (n div m)"
| modulo: "prolog_integer_evaluates S a n \<Longrightarrow> prolog_integer_evaluates S b m \<Longrightarrow> m \<noteq> 0 \<Longrightarrow>
    prolog_integer_evaluates S (LFun (LogicUser (prolog_integer_modulo S)) [a,b]) (n mod m)"

inductive prolog_integer_assignment where
  bind: "prolog_integer_assignment S n (LVar x)
    (Some (\<lambda>y. if y = x then LFun (LogicUser (prolog_integer_literal S n)) [] else LVar y))"
| match_literal: "prolog_integer_assignment S n (LFun (LogicUser (prolog_integer_literal S n)) [])
    (Some LVar)"
| mismatch: "LFun f xs \<noteq> LFun (LogicUser (prolog_integer_literal S n)) [] \<Longrightarrow>
    prolog_integer_assignment S n (LFun f xs) None"

definition prolog_integer_is where
  "prolog_integer_is S lhs expr result \<longleftrightarrow>
    (\<exists>n. prolog_integer_evaluates S expr n \<and> prolog_integer_assignment S n lhs result)"

definition prolog_integer_test where
  "prolog_integer_test S cmp lhs rhs held \<longleftrightarrow>
    (\<exists>n m. prolog_integer_evaluates S lhs n \<and> prolog_integer_evaluates S rhs m \<and>
      prolog_numeric_compare cmp (PrologInteger n) (PrologInteger m) = Some held)"

definition prolog_finite_operand_error where
  "prolog_finite_operand_error e \<longleftrightarrow> logic_finite e \<and> (\<exists>x. logic_subtree (LVar x) e)"

inductive prolog_is_instantiation_step where
  error: "prolog_finite_operand_error e \<Longrightarrow>
    prolog_is_instantiation_step is_name (LogicGoals (LogicAtom (LAtom is_name [a,e])#gs)#es) []"

inductive prolog_zero_divisor where
  binary: "f = prolog_integer_divide S \<or> f = prolog_integer_modulo S \<Longrightarrow>
    prolog_integer_evaluates S a n \<Longrightarrow> prolog_integer_evaluates S b 0 \<Longrightarrow>
    prolog_zero_divisor S (LFun (LogicUser f) [a,b])"

inductive prolog_integer_is_step where
  success: "prolog_integer_is S a e (Some mu) \<Longrightarrow>
    (\<forall>g\<in>set gs. \<forall>t\<in>set (logic_goal_terms g). logic_tree_arity_correct (logic_symbol_arity A) t) \<Longrightarrow>
    prolog_integer_is_step S is_name A (LogicGoals (LogicAtom (LAtom is_name [a,e])#gs)#es)
      (LogicGoals (map (logic_goal_map (logic_subst mu)) gs)#es)"
| failure: "prolog_integer_is S a e None \<Longrightarrow>
    prolog_integer_is_step S is_name A (LogicGoals (LogicAtom (LAtom is_name [a,e])#gs)#es) es"
| error: "prolog_is_instantiation_step is_name s t \<Longrightarrow> prolog_integer_is_step S is_name A s t"
| zero_divisor: "prolog_zero_divisor S e \<Longrightarrow>
    prolog_integer_is_step S is_name A (LogicGoals (LogicAtom (LAtom is_name [a,e])#gs)#es) []"

inductive prolog_integer_comparison_step where
  test: "prolog_integer_test S cmp a b held \<Longrightarrow>
    prolog_integer_comparison_step S name (LogicGoals (LogicAtom (LAtom (name cmp) [a,b])#gs)#es)
      (if held then LogicGoals gs#es else es)"
| instantiation_error: "logic_finite a \<Longrightarrow> logic_finite b \<Longrightarrow>
    (\<exists>x. logic_subtree (LVar x) a \<or> logic_subtree (LVar x) b) \<Longrightarrow>
    prolog_integer_comparison_step S name (LogicGoals (LogicAtom (LAtom (name cmp) [a,b])#gs)#es) []"

end
