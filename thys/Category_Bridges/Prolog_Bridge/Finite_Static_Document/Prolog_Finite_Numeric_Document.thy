theory Prolog_Finite_Numeric_Document
  imports Prolog_Finite_Disequality_Document
begin

lemma prolog_scalar_source_arity:
  "prolog_source_arity (prolog_literal_symbol prolog_source_numeric_signature v) = 0"
proof -
  have zero: "nat_of_string ''0'' = Inr 0" by code_simp
  show ?thesis by (cases v)
    (simp_all add: prolog_source_numeric_signature_def prolog_source_arity_def lpp_integer_name_def lpp_binary64_name_def zero)
qed

lemma prolog_numeric_preserves_stack:
  assumes literal: "\<And>v. A (prolog_literal_symbol S v) = 0"
    and step: "prolog_numeric_step S s t"
    and arity: "logic_runtime_state_correct A s" and rational: "list_all logic_rational_choice s"
    and safe: "list_all (prolog_static_choice allowed) s"
  shows "logic_runtime_state_correct A t \<and> list_all logic_rational_choice t \<and> list_all (prolog_static_choice allowed) t"
  using step
proof (cases rule: prolog_numeric_step.cases)
  case (assign_var e v x gs es)
  let ?\<sigma> = "\<lambda>y. if y=x then logic_embed (prolog_expression_source S (PrologLiteral v)) else LVar y"
  have wf: "logic_tree_arity_correct (logic_symbol_arity A) (?\<sigma> y)" for y
    by (simp add: literal logic_tree_arity_correct.application)
  have rat: "logic_rational (?\<sigma> y)" for y
    using logic_embed_rational[of "prolog_expression_source S (PrologLiteral v)"]
    by (auto split: if_splits)
  have tail: "list_all logic_rational_goal gs" using assign_var rational by simp
  have mapped: "list_all logic_rational_goal (map (logic_goal_map (logic_subst ?\<sigma>)) gs)"
    by (rule logic_rational_map_goals[OF _ tail]) (simp add: logic_substitution_in_def rat)
  show ?thesis using assign_var arity rational safe mapped
    by (auto simp: list_all_iff intro: logic_runtime_goal_subst[OF wf] )
qed (use arity rational safe in auto)

end
