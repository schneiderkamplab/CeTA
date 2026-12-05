theory Prolog_Integer_Evaluation
  imports "Category_Specifications.Prolog_Integer_Arithmetic_Spec"
    "Category_LP_Bridge.LP_Cut_Ranked_Representation" "Category_LP_Library.LP_Prolog_Arithmetic"
begin

definition prolog_ranked_integer_signature :: "(string \<times> nat) prolog_integer_signature" where
  "prolog_ranked_integer_signature = \<lparr>
    prolog_integer_literal = (\<lambda>n. (lpp_integer_name n,0)),
    prolog_integer_positive = (''1:prolog_data_2b'',1),
    prolog_integer_negate = (''1:prolog_data_2d'',1),
    prolog_integer_add = (''2:prolog_data_2b'',2),
    prolog_integer_subtract = (''2:prolog_data_2d'',2),
    prolog_integer_multiply = (''2:prolog_data_2a'',2),
    prolog_integer_divide = (''2:prolog_data_646976'',2),
    prolog_integer_modulo = (''2:prolog_data_6d6f64'',2)\<rparr>"

lemma prolog_ranked_integer_symbols:
  "prolog_integer_literal prolog_ranked_integer_signature n = (lpp_integer_name n,0)"
  "prolog_integer_positive prolog_ranked_integer_signature = (''1:prolog_data_2b'',1::nat)"
  "prolog_integer_negate prolog_ranked_integer_signature = (''1:prolog_data_2d'',1::nat)"
  "prolog_integer_add prolog_ranked_integer_signature = (''2:prolog_data_2b'',2::nat)"
  "prolog_integer_subtract prolog_ranked_integer_signature = (''2:prolog_data_2d'',2::nat)"
  "prolog_integer_multiply prolog_ranked_integer_signature = (''2:prolog_data_2a'',2::nat)"
  "prolog_integer_divide prolog_ranked_integer_signature = (''2:prolog_data_646976'',2::nat)"
  "prolog_integer_modulo prolog_ranked_integer_signature = (''2:prolog_data_6d6f64'',2::nat)"
  by (simp_all add: prolog_ranked_integer_signature_def)

lemma prolog_native_integer_evaluation:
  assumes "lpp_integer_evaluation t n"
  shows "prolog_integer_evaluates prolog_ranked_integer_signature (cut_rank_tree (cut_tree_back t)) n"
  using assms
  by (induction rule: lpp_integer_evaluation.induct)
    (auto simp: lpp_integer_value_def numeral_2_eq_2
      intro: prolog_integer_evaluates.intros[where S=prolog_ranked_integer_signature,
        simplified prolog_ranked_integer_symbols numeral_2_eq_2 One_nat_def])

corollary prolog_checked_integer_expression:
  assumes "lpp_expression_check K e" "\<And>x. x\<in>set K \<Longrightarrow> eta x=lpp_integer_value (rho x)"
  shows "prolog_integer_evaluates prolog_ranked_integer_signature
    (cut_rank_tree (cut_tree_back (lp_ieval (lpp_expression_term e) eta))) (lpp_expression_value e rho)"
  by (rule prolog_native_integer_evaluation[OF lpp_expression_evaluation[OF assms]])

end
