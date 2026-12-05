theory Prolog_Finite_Numeric
  imports "Category_Prolog_Head_Match_Bridge.Prolog_Finite_Triple_Arithmetic"
    "Category_Prolog_Binary64_Bridge.Prolog_Comparison_Execution"
begin

definition prolog_source_numeric_signature :: "string prolog_numeric_signature" where
  "prolog_source_numeric_signature = \<lparr>
    prolog_literal_symbol = prolog_literal_name, prolog_operator_symbol = prolog_operator_name,
    prolog_assignment_symbol = ''2:is'', prolog_comparison_symbol = prolog_comparison_name \<rparr>"

fun prolog_expression_value :: "prolog_expression \<Rightarrow> (string lp_cut_symbol,string) lp_iterm" where
  "prolog_expression_value (PrologLiteral v) = LPIFun (LPCUser (prolog_literal_name v)) []"
| "prolog_expression_value (PrologBinary opr a b) = LPIFun (LPCUser (prolog_operator_name opr))
    [prolog_expression_value a,prolog_expression_value b]"

lemma prolog_encode_expression:
  "cut_tree (logic_embed (prolog_expression_source prolog_source_numeric_signature e)) = prolog_expression_value e"
  by (induct e) (simp_all add: prolog_source_numeric_signature_def)

lemma prolog_expression_ground: "lp_seg_ground (prolog_expression_value e)"
  by (induct e) (auto intro: lp_seg_ground.intros)

lemma prolog_expression_integer_agreement:
  "lpp_integer_evaluation (prolog_expression_value e) n \<Longrightarrow> prolog_evaluate e = Some (PrologInteger n)"
proof (induct e arbitrary: n)
  case (PrologLiteral v)
  have different: "lpp_binary64_name b \<noteq> lpp_integer_name m" for b m
    using lpp_binary64_not_integer[of b m] by (simp add: lpp_binary64_value_def lpp_integer_value_def)
  from PrologLiteral.prems show ?case
    by (cases rule: lpp_integer_evaluation.cases; cases v)
      (auto simp: lpp_integer_value_def different dest: lpp_integer_name_injective)
next
  case (PrologBinary opr a b)
  from PrologBinary.prems show ?case
    by (cases rule: lpp_integer_evaluation.cases; cases opr)
      (auto simp: lpp_integer_value_def PrologBinary.hyps)
qed

theorem prolog_finite_numeric_is:
  "lpp_finite_is_outcome a (prolog_expression_value e)
    (case prolog_evaluate e of None \<Rightarrow> LPPBuiltinError
     | Some v \<Rightarrow> (case lpp_scalar_unifier a (prolog_literal_name v) of
          None \<Rightarrow> LPPBuiltinFailure | Some mu \<Rightarrow> LPPBuiltinSuccess mu))"
proof (cases "\<exists>n. lpp_integer_evaluation (prolog_expression_value e) n")
  case True
  then obtain n where ev: "lpp_integer_evaluation (prolog_expression_value e) n" by blast
  have "lpp_scalar_unifier a (lpp_integer_name n) = lpp_integer_unifier a n"
    by (cases a) (simp_all add: lpp_integer_value_def)
  then show ?thesis using prolog_expression_integer_agreement[OF ev]
    by (simp add: lpp_finite_is_integer[OF ev] lpp_integer_is_outcome_exact[OF ev])
next
  case False
  with prolog_expression_ground[of e] show ?thesis
    by (cases "prolog_evaluate e")
      (auto simp: lpp_finite_is_outcome_def lpp_finite_instantiation_error_def)
qed

lemma prolog_finite_assignment_error_step:
  assumes "prolog_assignment_error prolog_source_numeric_signature s t"
  shows "(cut_state s,cut_state t) \<in> lpp_atomic_source P lpp_builtin_signature lpp_finite_source_builtin"
  using assms
proof (cases rule: prolog_assignment_error.cases)
  case (evaluation e a gs es)
  have builtin: "lpp_finite_source_builtin ''2:is'' [cut_tree a,prolog_expression_value e] LPPBuiltinError"
    using evaluation prolog_finite_numeric_is[where a="cut_tree a" and e=e]
    by (simp add: lpp_finite_source_builtin_def)
  have assign: "prolog_assignment_symbol prolog_source_numeric_signature = ''2:is''" by (simp add: prolog_source_numeric_signature_def)
  from evaluation lpp_atomic_source.error[where U=lpp_finite_source_builtin, OF builtin, where gs="map cut_igoal gs" and es="cut_state es" and P=P and B=lpp_builtin_signature]
  show ?thesis by (simp add: prolog_encode_expression assign)
qed

theorem prolog_finite_triple_checked_query_with_numeric_errors:
  fixes args :: "(string logic_symbol,string) fo_term list" and SP :: "string lpp_success_clause list"
    and fallback :: "(string,nat list) lab"
  assumes "tp_spec I" "dpp_spec J"
    "check_lpp_established_finite_triples I J fuel (cut_program P) D Q T roots contexts blocks q modes chain_pred predicates constructors
      D' Q' outs fallback dnames pnames marks filters q' n positions labs proofs"
    "lpp_check_transfer_program T SP receipts"
    "logic_query (logic_symbol_arity A) (LogicUser q) modes (LAtom (LogicUser q) args)"
    and simulate: "\<And>s t. (s,t) \<in> other \<Longrightarrow>
      \<not> lpp_builtin_domain_bad lpp_builtin_signature lpp_finite_source_domain (cut_state s) \<Longrightarrow>
      (cut_state s,cut_state t) \<in> lpp_atomic_source (cut_program P) lpp_builtin_signature lpp_finite_source_builtin"
  shows "SN_on (({(s,t). prolog_branch_step ''2:;'' ''2:->'' s t \<or> logic_admin s = Some t} \<union>
    ({(s,t). prolog_defined_call lpp_builtin_signature P s t} \<union> ({(s,t). prolog_failed_head A P s t} \<union> ({(s,t). prolog_successful_head A P s t} \<union> ({(s,t). prolog_integer_is_step prolog_source_integer_signature ''2:is'' A s t} \<union> ({(s,t). prolog_integer_comparison_step prolog_source_integer_signature prolog_comparison_name s t} \<union> ({(s,t). prolog_assignment_error prolog_source_numeric_signature s t} \<union> other))))))) \<union> {(s,t). prolog_undefined_call lpp_builtin_signature P s t})
    {[LogicGoals [LogicAtom (LAtom q (map logic_embed args))]]}"
  by (rule prolog_finite_triple_checked_query_with_integer_comparisons[OF assms(1-5)])
    (auto intro: prolog_finite_assignment_error_step simulate)

end
