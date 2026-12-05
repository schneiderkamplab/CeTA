theory Prolog_Binary64_Values
  imports "Category_Specifications.Prolog_Binary64_Spec" "Category_LP_Library.LP_Prolog_Binary64_Actions"
begin

lemma prolog_binary64_fraction_native:
  "prolog_binary64_fraction bits =
    (if lpp_binary64_finite bits then Some (lpp_binary64_fraction bits) else None)"
  by (simp add: prolog_binary64_fraction_def lpp_binary64_finite_def lpp_binary64_fraction_def Let_def)

lemma prolog_round_even_sound:
  assumes "0 < d"
  shows "prolog_nearest_even n d (lpp_round_even_div n d)"
  using lpp_round_even_div_nearest[OF assms] assms
  by (auto simp: prolog_nearest_even_def lpp_round_even_div_def Let_def split: if_splits)

fun prolog_scalar_of_machine where
  "prolog_scalar_of_machine (LPPMachineInteger n) = PrologInteger n"
| "prolog_scalar_of_machine (LPPMachineFloat b) = PrologBinary64 b"

lemma prolog_scalar_ratio_native:
  "lpp_machine_valid x \<Longrightarrow> prolog_scalar_ratio (prolog_scalar_of_machine x) = Some (lpp_machine_fraction x)"
  by (cases x) (simp_all add: prolog_binary64_fraction_native)

fun prolog_comparison_of_machine where
  "prolog_comparison_of_machine LPPIntLess r = (if r then PrologGreater else PrologLess)"
| "prolog_comparison_of_machine LPPIntLessEqual r = (if r then PrologGreaterEqual else PrologLessEqual)"
| "prolog_comparison_of_machine LPPIntEqual r = PrologEqual"
| "prolog_comparison_of_machine LPPIntNotEqual r = PrologNotEqual"

lemma prolog_numeric_compare_native:
  assumes "lpp_machine_valid x" "lpp_machine_valid y"
  shows "prolog_numeric_compare (prolog_comparison_of_machine c r)
    (prolog_scalar_of_machine x) (prolog_scalar_of_machine y) =
    (let (n,d) = lpp_machine_fraction (if r then y else x);
         (m,e) = lpp_machine_fraction (if r then x else y)
     in Some (lpp_integer_compare c (n*e) (m*d)))"
  using prolog_scalar_ratio_native[OF assms(1)] prolog_scalar_ratio_native[OF assms(2)]
  by (cases c; cases r; cases "lpp_machine_fraction x"; cases "lpp_machine_fraction y";
      simp add: prolog_numeric_compare_def eq_commute)

lemma prolog_checked_compare:
  assumes step: "lpp_machine_no_step fuel P (LPCGoals (LPCAtom (Fun (LPCUser f) [a,b])#gs)#saved)
    (LPPMCompare left right held) successor_stack"
  obtains c reversed x y where
    "a = lpp_machine_expression_term left" "b = lpp_machine_expression_term right"
    "lpp_source_comparison f = Some (c,reversed)" "lpp_machine_evaluate left = Some x"
    "lpp_machine_evaluate right = Some y"
    "prolog_numeric_compare (prolog_comparison_of_machine c reversed)
       (prolog_scalar_of_machine x) (prolog_scalar_of_machine y) = Some held"
    "successor_stack = (if held then LPCGoals gs#saved else saved)"
proof -
  from step obtain c reversed x y where
    name: "lpp_source_comparison f = Some (c,reversed)" and
    left: "lpp_machine_evaluate left = Some x" and right: "lpp_machine_evaluate right = Some y" and
    terms: "a = lpp_machine_expression_term left" "b = lpp_machine_expression_term right" and
    held: "held = lpp_integer_compare c
      (fst (lpp_machine_fraction (if reversed then y else x)) * snd (lpp_machine_fraction (if reversed then x else y)))
      (fst (lpp_machine_fraction (if reversed then x else y)) * snd (lpp_machine_fraction (if reversed then y else x)))" and
    successor_stack: "successor_stack = (if held then LPCGoals gs#saved else saved)"
    by (auto simp: Let_def split: option.splits prod.splits)
  show thesis
    apply (rule that[OF terms name left right _ successor_stack])
    using prolog_numeric_compare_native[OF lpp_machine_evaluate_valid[OF left]
      lpp_machine_evaluate_valid[OF right], where c=c and r=reversed]
    by (cases reversed; simp add: held split_def Let_def)
qed

end
