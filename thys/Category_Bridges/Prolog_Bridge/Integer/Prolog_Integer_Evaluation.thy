theory Prolog_Integer_Evaluation
  imports "Category_Specifications.Prolog_Integer_Arithmetic_Spec"
    "Category_LP_Bridge.LP_Cut_Ranked_Representation" "Category_LP_Library.LP_Prolog_Finite_Is"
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

lemma prolog_native_integer_assignment:
  "prolog_integer_assignment prolog_ranked_integer_signature n (cut_rank_tree (cut_tree_back a))
    (map_option (\<lambda>mu x. cut_rank_tree (cut_tree_back (mu x))) (lpp_integer_unifier a n))"
proof (cases a)
  case (LPIVar x)
  show ?thesis unfolding LPIVar
    by (simp add: fun_upd_def lpp_integer_value_def if_distrib[of cut_tree_back]
      if_distrib[of cut_rank_tree] prolog_integer_assignment.bind[where S=prolog_ranked_integer_signature,
      simplified prolog_ranked_integer_symbols] cong: if_cong)
next
  case (LPIFun f ts)
  show ?thesis
  proof (cases "a = lpp_integer_value n")
    case True
    then show ?thesis by (simp add: lpp_integer_value_def
      prolog_integer_assignment.match_literal[where S=prolog_ranked_integer_signature,
      simplified prolog_ranked_integer_symbols])
  next
    case False
    hence "cut_rank_tree (cut_tree_back a) \<noteq> cut_rank_tree (cut_tree_back (lpp_integer_value n))"
      by (metis cut_unrank_rank_tree cut_tree_native_roundtrip)
    with False show ?thesis unfolding LPIFun
      by (auto simp: lpp_integer_value_def prolog_integer_assignment.mismatch[where S=prolog_ranked_integer_signature,
        simplified prolog_ranked_integer_symbols])
  qed
qed

corollary prolog_native_integer_is:
  "lpp_integer_evaluation e n \<Longrightarrow> prolog_integer_is prolog_ranked_integer_signature
    (cut_rank_tree (cut_tree_back a)) (cut_rank_tree (cut_tree_back e))
    (map_option (\<lambda>mu x. cut_rank_tree (cut_tree_back (mu x))) (lpp_integer_unifier a n))"
  unfolding prolog_integer_is_def by (blast intro: prolog_native_integer_evaluation prolog_native_integer_assignment)

fun prolog_integer_comparison_dispatch where
  "prolog_integer_comparison_dispatch PrologLess = (LPPIntLess,False)"
| "prolog_integer_comparison_dispatch PrologGreater = (LPPIntLess,True)"
| "prolog_integer_comparison_dispatch PrologLessEqual = (LPPIntLessEqual,False)"
| "prolog_integer_comparison_dispatch PrologGreaterEqual = (LPPIntLessEqual,True)"
| "prolog_integer_comparison_dispatch PrologEqual = (LPPIntEqual,False)"
| "prolog_integer_comparison_dispatch PrologNotEqual = (LPPIntNotEqual,False)"

lemma prolog_native_integer_test:
  assumes "lpp_integer_compare_outcome (fst (prolog_integer_comparison_dispatch cmp))
    (if snd (prolog_integer_comparison_dispatch cmp) then b else a)
    (if snd (prolog_integer_comparison_dispatch cmp) then a else b) result"
  shows "\<exists>held. prolog_integer_test prolog_ranked_integer_signature cmp
    (cut_rank_tree (cut_tree_back a)) (cut_rank_tree (cut_tree_back b)) held \<and>
    result = (if held then LPPBuiltinSuccess LPIVar else LPPBuiltinFailure)"
  using assms by (cases cmp)
    (fastforce simp: lpp_integer_compare_outcome_def prolog_integer_test_def prolog_numeric_compare_def
      intro: prolog_native_integer_evaluation)+

lemma prolog_finite_public_value:
  "lpp_finite_term e \<Longrightarrow> logic_finite (cut_rank_tree (cut_tree_back e))"
proof (induct rule: lpp_finite_term.induct)
  case (variable x)
  then show ?case by (auto simp: logic_finite_def intro!: exI[of _ "SVar x"])
next
  case (node ts f)
  let ?val = "\<lambda>t. cut_rank_tree (cut_tree_back t)"
  let ?rep = "\<lambda>t. SOME u. ?val t = logic_embed u"
  have rep: "logic_embed (?rep t) = ?val t" if "t \<in> set ts" for t
    using node that someI_ex[of "\<lambda>u. ?val t = logic_embed u"]
    by (auto simp: list_all_iff logic_finite_def)
  have mapped: "map logic_embed (map ?rep ts) = map ?val ts"
    by (simp only: map_map comp_def; rule map_cong[OF refl]; simp add: rep)
  show ?case unfolding logic_finite_def
    by (rule exI[of _ "SFun (cut_rank_symbol (cut_symbol_back f) (length ts)) (map ?rep ts)"])
      (use mapped in \<open>simp add: map_map o_def\<close>)
qed

lemma prolog_finite_variable_occurs:
  "lpp_finite_term e \<Longrightarrow> \<not> lp_seg_ground e \<Longrightarrow>
    \<exists>x. logic_subtree (LVar x) (cut_rank_tree (cut_tree_back e))"
  by (induct rule: lpp_finite_term.induct)
    (fastforce simp: list_all_iff comp_def intro: logic_subtree.intros)+

lemma prolog_native_finite_operand_error:
  "lpp_finite_instantiation_error e \<Longrightarrow> prolog_finite_operand_error (cut_rank_tree (cut_tree_back e))"
  unfolding lpp_finite_instantiation_error_def prolog_finite_operand_error_def
  by (blast intro: prolog_finite_public_value prolog_finite_variable_occurs)

lemma prolog_checked_finite_is_error:
  assumes "lpp_check_finite_instantiation_error G F e"
    "\<And>x. x\<in>G \<Longrightarrow> lp_seg_ground (eta x)" "\<And>x. x\<in>F \<Longrightarrow> \<exists>y. eta x=LPIVar y"
  shows "prolog_finite_operand_error (cut_rank_tree (cut_tree_back (lp_ieval e eta))) \<and>
    (lpp_finite_is_outcome a (lp_ieval e eta) result \<longleftrightarrow> result=LPPBuiltinError)"
proof -
  have err: "lpp_finite_instantiation_error (lp_ieval e eta)"
    by (rule lpp_checked_finite_instantiation_error[OF assms(1)]) (auto intro: assms(2,3))
  show ?thesis using prolog_native_finite_operand_error[OF err] lpp_finite_is_instantiation_error[OF err] by blast
qed

end
