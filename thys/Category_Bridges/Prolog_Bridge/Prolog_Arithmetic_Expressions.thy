theory Prolog_Arithmetic_Expressions
  imports Prolog_Binary64_Values "Category_Specifications.Prolog_Arithmetic_Spec"
begin

lemma prolog_round_fraction_native:
  "prolog_round_fraction z n d = lpp_binary64_round_fraction z n d"
  by (simp only: prolog_round_fraction_def prolog_round_significand_def
      prolog_magnitude_exponent_def prolog_pack_def lpp_binary64_round_fraction_def
      lpp_round_even_div_def Let_def)

lemma prolog_rounded_result:
  assumes "lpp_machine_rounded z n d = Some v"
  obtains b where "v = LPPMachineFloat b" "prolog_round_fraction z n d = Some b"
    "lpp_binary64_finite b"
  using assms by (auto simp: lpp_machine_rounded_def prolog_round_fraction_native
    split: option.splits if_splits)

lemma prolog_converted_bits:
  assumes "lpp_machine_float a = Some b"
  shows "prolog_scalar_bits (prolog_scalar_of_machine a) = Some b" "lpp_binary64_finite b"
  using assms
  by (cases a; auto simp: prolog_binary64_fraction_native lpp_machine_rounded_def
      prolog_round_fraction_native split: option.splits if_splits lpp_machine_scalar.splits)+

fun prolog_operator_name where
  "prolog_operator_name PrologAdd = ''2:prolog_data_2b''"
| "prolog_operator_name PrologSubtract = ''2:prolog_data_2d''"
| "prolog_operator_name PrologMultiply = ''2:prolog_data_2a''"
| "prolog_operator_name PrologDivide = ''2:prolog_data_2f''"

lemma prolog_floating_native:
  assumes res: "lpp_machine_float_binary (prolog_operator_name opr) a b = Some v"
  shows "prolog_floating opr (prolog_scalar_of_machine a) (prolog_scalar_of_machine b) =
    Some (prolog_scalar_of_machine v)"
proof -
  from res obtain x y where x: "lpp_machine_float a = Some x" and y: "lpp_machine_float b = Some y"
    by (auto simp: lpp_machine_float_binary_def split: option.splits prod.splits)
  obtain n d where l: "lpp_binary64_fraction x = (n,d)" by (cases "lpp_binary64_fraction x")
  obtain m e where r: "lpp_binary64_fraction y = (m,e)" by (cases "lpp_binary64_fraction y")
  show ?thesis using res
    by (cases opr; simp add: lpp_machine_float_binary_def prolog_floating_def
        x y prolog_converted_bits[OF x] prolog_converted_bits[OF y]
        prolog_binary64_fraction_native l r Let_def lpp_binary64_negative_def;
        elim prolog_rounded_result; simp)
qed

lemma prolog_arithmetic_native:
  assumes "lpp_machine_binary (prolog_operator_name opr) a b = Some v"
  shows "prolog_arithmetic opr (prolog_scalar_of_machine a) (prolog_scalar_of_machine b) =
    Some (prolog_scalar_of_machine v)"
  using assms prolog_floating_native[of opr a b v]
  by (cases a; cases b; cases opr; auto)

inductive prolog_represents_expression :: "(string lp_cut_symbol,string) term \<Rightarrow> prolog_expression \<Rightarrow> bool" where
  literal: "lpp_machine_valid v \<Longrightarrow> prolog_represents_expression (lpp_machine_term v)
    (PrologLiteral (prolog_scalar_of_machine v))"
| binary: "prolog_represents_expression a left \<Longrightarrow> prolog_represents_expression b right \<Longrightarrow>
    prolog_represents_expression (Fun (LPCUser (prolog_operator_name opr)) [a,b])
      (PrologBinary opr left right)"

lemma prolog_evaluated_expression:
  assumes "lpp_machine_evaluate e = Some v"
  shows "\<exists>expr. prolog_represents_expression (lpp_machine_expression_term e) expr \<and>
    prolog_evaluate expr = Some (prolog_scalar_of_machine v)"
  using assms
proof (induct e arbitrary: v)
  case (LPPMachineLiteral a)
  then show ?case by (auto split: if_splits intro!: exI conjI prolog_represents_expression.literal
    simp: prolog_scalar_ratio_native)
next
  case (LPPMachineBinary f a b)
  from LPPMachineBinary.prems obtain x y where name: "lpp_machine_binary_name f"
    and a: "lpp_machine_evaluate a = Some x" and b: "lpp_machine_evaluate b = Some y"
    and result: "lpp_machine_binary f x y = Some v"
    by (auto split: if_splits option.splits prod.splits)
  from name obtain opr where f: "f = prolog_operator_name opr"
    by (auto simp: lpp_machine_binary_name_def; metis prolog_operator_name.simps)
  obtain l where l: "prolog_represents_expression (lpp_machine_expression_term a) l"
    "prolog_evaluate l = Some (prolog_scalar_of_machine x)" using LPPMachineBinary.hyps(1)[OF a] by blast
  obtain r where r: "prolog_represents_expression (lpp_machine_expression_term b) r"
    "prolog_evaluate r = Some (prolog_scalar_of_machine y)" using LPPMachineBinary.hyps(2)[OF b] by blast
  show ?case using l r result unfolding f
    by (auto intro!: exI[of _ "PrologBinary opr l r"] prolog_represents_expression.binary
      intro: prolog_arithmetic_native)
qed

end
