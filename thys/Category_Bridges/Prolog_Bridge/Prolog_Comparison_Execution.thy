theory Prolog_Comparison_Execution
  imports Prolog_Arithmetic_Expressions "Category_Specifications.Prolog_Execution_Spec"
begin

fun prolog_literal_name where
  "prolog_literal_name (PrologInteger n) = lpp_integer_name n"
| "prolog_literal_name (PrologBinary64 b) = lpp_binary64_name b"

fun prolog_comparison_name where
  "prolog_comparison_name PrologLess = ''2:<''"
| "prolog_comparison_name PrologGreater = ''2:>''"
| "prolog_comparison_name PrologLessEqual = ''2:=<''"
| "prolog_comparison_name PrologGreaterEqual = ''2:>=''"
| "prolog_comparison_name PrologEqual = ''2:=:=''"
| "prolog_comparison_name PrologNotEqual = map char_of_nat [50,58,61,92,61]"

definition prolog_ranked_signature :: "(string \<times> nat) prolog_numeric_signature" where
  "prolog_ranked_signature = \<lparr>
    prolog_literal_symbol = (\<lambda>v. (prolog_literal_name v,0)),
    prolog_operator_symbol = (\<lambda>opr. (prolog_operator_name opr,2)),
    prolog_assignment_symbol = (''2:is'',2),
    prolog_comparison_symbol = (\<lambda>cmp. (prolog_comparison_name cmp,2))\<rparr>"

lemma prolog_comparison_name_native:
  "lpp_source_comparison f = Some (c,r) \<Longrightarrow> prolog_comparison_name (prolog_comparison_of_machine c r) = f"
  by (auto split: if_splits)

lemma prolog_checked_comparison_execution:
  assumes step: "lpp_machine_no_step fuel P (LPCGoals (LPCAtom (Fun (LPCUser f) [a,b])#gs)#saved)
    (LPPMCompare left right held) successor_stack"
  obtains l r where "prolog_represents_expression a l" "prolog_represents_expression b r"
    "prolog_numeric_step prolog_ranked_signature
      (LogicGoals (LogicAtom (LAtom (f,2)
        [logic_embed (prolog_expression_source prolog_ranked_signature l),
         logic_embed (prolog_expression_source prolog_ranked_signature r)])#public_goals)#public_saved)
      (if held then LogicGoals public_goals#public_saved else public_saved)"
    "successor_stack = (if held then LPCGoals gs#saved else saved)"
proof -
  obtain c rev x y where terms: "a = lpp_machine_expression_term left" "b = lpp_machine_expression_term right"
    and name: "lpp_source_comparison f = Some (c,rev)" and left: "lpp_machine_evaluate left = Some x"
    and right: "lpp_machine_evaluate right = Some y" and cmp: "prolog_numeric_compare
      (prolog_comparison_of_machine c rev) (prolog_scalar_of_machine x) (prolog_scalar_of_machine y) = Some held"
    and successor_stack: "successor_stack = (if held then LPCGoals gs#saved else saved)"
    using prolog_checked_compare[OF step] by blast
  obtain l r where reps: "prolog_represents_expression a l" "prolog_represents_expression b r"
    and el: "prolog_evaluate l = Some (prolog_scalar_of_machine x)"
    and er: "prolog_evaluate r = Some (prolog_scalar_of_machine y)"
    using prolog_evaluated_expression[OF left] prolog_evaluated_expression[OF right] terms by blast
  show thesis
    apply (rule that[OF reps _ successor_stack])
    using prolog_numeric_step.compare[OF cmp el er, where S=prolog_ranked_signature and gs=public_goals and es=public_saved]
    by (simp add: prolog_ranked_signature_def prolog_comparison_name_native[OF name])
qed

end
