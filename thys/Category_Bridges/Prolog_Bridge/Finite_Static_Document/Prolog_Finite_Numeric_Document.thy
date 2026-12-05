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

lemma prolog_integer_is_preserves_stack:
  assumes literal: "\<And>n. A (prolog_integer_literal S n) = 0"
    and step: "prolog_integer_is_step S is_name A s t"
    and arity: "logic_runtime_state_correct A s" and rational: "list_all logic_rational_choice s"
    and safe: "list_all (prolog_static_choice allowed) s"
  shows "logic_runtime_state_correct A t \<and> list_all logic_rational_choice t \<and> list_all (prolog_static_choice allowed) t"
  using step
proof (cases rule: prolog_integer_is_step.cases)
  case (success a e mu gs es)
  obtain n where out: "prolog_integer_assignment S n a (Some mu)"
    using success(3) unfolding prolog_integer_is_def by blast
  have wf: "logic_tree_arity_correct (logic_symbol_arity A) (mu y)" for y
    using out by (cases rule: prolog_integer_assignment.cases) (auto simp: literal intro: logic_tree_arity_correct.application)
  have rat: "logic_rational (mu y)" for y
    using out logic_embed_rational[of "SFun (LogicUser (prolog_integer_literal S n)) []"]
    by (cases rule: prolog_integer_assignment.cases) auto
  have tail: "list_all logic_rational_goal gs" using success rational by simp
  have mapped: "list_all logic_rational_goal (map (logic_goal_map (logic_subst mu)) gs)"
    by (rule logic_rational_map_goals[OF _ tail]) (simp add: logic_substitution_in_def rat)
  show ?thesis using success arity rational safe mapped
    by (auto simp: list_all_iff intro: logic_runtime_goal_subst[OF wf])
qed (use arity rational safe in \<open>auto elim: prolog_is_instantiation_step.cases\<close>)

lemma prolog_integer_comparison_preserves_stack:
  assumes step: "prolog_integer_comparison_step S cmp_name s t"
    and arity: "logic_runtime_state_correct A s" and rational: "list_all logic_rational_choice s"
    and safe: "list_all (prolog_static_choice allowed) s"
  shows "logic_runtime_state_correct A t \<and> list_all logic_rational_choice t \<and> list_all (prolog_static_choice allowed) t"
  using assms by (cases rule: prolog_integer_comparison_step.cases) auto

definition prolog_source_arithmetic_step where
  "prolog_source_arithmetic_step s t \<longleftrightarrow>
    prolog_integer_is_step prolog_source_integer_signature ''2:is'' prolog_source_arity s t \<or>
    prolog_integer_comparison_step prolog_source_integer_signature prolog_comparison_name s t \<or>
    prolog_numeric_step prolog_source_numeric_signature s t \<or> prolog_assignment_error prolog_source_numeric_signature s t"

lemma prolog_arithmetic_dispatch_edge:
  assumes step: "prolog_source_arithmetic_step s t" and arity: "logic_runtime_state_correct prolog_source_arity s"
    and rational: "list_all logic_rational_choice s" and safe: "list_all (prolog_static_choice allowed) s"
  shows "(cut_state s,cut_state t) \<in> lpp_atomic_source P lpp_builtin_signature lpp_finite_source_builtin \<and>
    logic_runtime_state_correct prolog_source_arity t \<and> list_all logic_rational_choice t \<and> list_all (prolog_static_choice allowed) t"
proof -
  have literal: "prolog_source_arity (prolog_integer_literal prolog_source_integer_signature n) = 0" for n
    using prolog_scalar_source_arity[of "PrologInteger n"]
    by (simp add: prolog_source_numeric_signature_def prolog_source_integer_signature_def)
  from step show ?thesis unfolding prolog_source_arithmetic_step_def
    using prolog_integer_is_preserves_stack[OF literal _ arity rational safe]
      prolog_integer_comparison_preserves_stack[where S=prolog_source_integer_signature and cmp_name=prolog_comparison_name and t=t, OF _ arity rational safe]
      prolog_numeric_preserves_stack[OF prolog_scalar_source_arity _ arity rational safe]
    by (auto intro: prolog_finite_integer_step prolog_finite_integer_comparison_step prolog_finite_numeric_step
      prolog_finite_assignment_error_step elim: prolog_assignment_error.cases)
qed

definition prolog_finite_arithmetic_predicate where
  "prolog_finite_arithmetic_predicate f \<longleftrightarrow> f \<in> set (''2:is'' # map prolog_comparison_name [PrologLess,PrologGreater,PrologLessEqual,PrologGreaterEqual,PrologEqual,PrologNotEqual])"

fun prolog_with_arithmetic where
  "prolog_with_arithmetic other (LogicGoals (LogicAtom (LAtom p ts) # gs) # es) t =
    (if prolog_finite_arithmetic_predicate p then prolog_source_arithmetic_step (LogicGoals (LogicAtom (LAtom p ts) # gs) # es) t
     else other (LogicGoals (LogicAtom (LAtom p ts) # gs) # es) t)"
| "prolog_with_arithmetic other s t = other s t"

definition prolog_finite_arithmetic_query where
  "prolog_finite_arithmetic_query names xml = (case prolog_finite_triple_public_query xml of
    Some (P,q,modes) \<Rightarrow> (if logic_cut_problem prolog_source_arity P q modes \<and>
      prolog_closed_predicates names P \<and> q\<in>set names \<and> list_all (\<lambda>f. prolog_finite_arithmetic_predicate f \<or> f\<notin>fst ` lpp_builtin_signature) names
      then Some (P,q,modes) else None)
    | None \<Rightarrow> None)"

theorem prolog_finite_arithmetic_document_termination:
  assumes read: "prolog_finite_arithmetic_query names xml = Some (P,q,modes)"
  shows "prolog_dispatch_terminates prolog_source_arity (\<lambda>f. f\<in>fst ` lpp_builtin_signature) (prolog_with_arithmetic other) P q modes"
proof -
  have accepted: "prolog_finite_triple_public_query xml = Some (P,q,modes)"
    and problem: "logic_cut_problem prolog_source_arity P q modes" and closed: "prolog_closed_predicates names P"
    and query: "q\<in>set names" and supported: "\<And>f. f\<in>set names \<Longrightarrow> f\<in>fst ` lpp_builtin_signature \<Longrightarrow> prolog_finite_arithmetic_predicate f"
    using read by (auto simp: prolog_finite_arithmetic_query_def list_all_iff split: option.splits prod.splits if_splits)
  show ?thesis
  proof (rule prolog_finite_dispatch_termination[OF accepted query])
    fix s t assume edge: "prolog_dispatch_step prolog_source_arity (\<lambda>f. f\<in>fst ` lpp_builtin_signature) (prolog_with_arithmetic other) P s t"
      and live: "t \<noteq> []" and arity: "logic_runtime_state_correct prolog_source_arity s"
      and rat: "list_all logic_rational_choice s" and safe: "list_all (prolog_static_choice (\<lambda>f. f\<in>set names)) s"
    show "(cut_state s,cut_state t) \<in> lpp_atomic_source (cut_program P) lpp_builtin_signature lpp_finite_source_builtin \<and>
      logic_runtime_state_correct prolog_source_arity t \<and> list_all logic_rational_choice t \<and> list_all (prolog_static_choice (\<lambda>f. f\<in>set names)) t"
    proof (rule prolog_finite_library_dispatch[OF edge live problem closed _ arity rat safe])
      fix p ts gs es assume src: "s = LogicGoals (LogicAtom (LAtom p ts) # gs) # es"
        and mem: "p\<in>set names" and reserved: "p\<in>fst ` lpp_builtin_signature" and b: "prolog_with_arithmetic other s t"
      have step: "prolog_source_arithmetic_step s t" using src b supported[OF mem reserved] by simp
      show "(cut_state s,cut_state t) \<in> lpp_atomic_source (cut_program P) lpp_builtin_signature lpp_finite_source_builtin \<and>
        logic_runtime_state_correct prolog_source_arity t \<and> list_all logic_rational_choice t \<and> list_all (prolog_static_choice (\<lambda>f. f\<in>set names)) t"
        by (rule prolog_arithmetic_dispatch_edge[OF step arity rat safe])
    qed
  qed
qed

end
