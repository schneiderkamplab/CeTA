theory Prolog_Finite_Triple_Arithmetic
  imports Prolog_Head_Match "Category_Specifications.Prolog_Integer_Arithmetic_Spec"
begin

lemma prolog_public_finite_operand_error:
  assumes "prolog_finite_operand_error e"
  shows "lpp_finite_instantiation_error (cut_tree e)"
proof -
  obtain t x where tree: "e = logic_embed t" and occ: "logic_subtree (LVar x) e"
    using assms unfolding prolog_finite_operand_error_def logic_finite_def by blast
  have ng: "logic_subtree (LVar x) (logic_embed u) \<Longrightarrow> \<not> lp_seg_ground (cut_tree (logic_embed u))" for u
    by (induct u) (auto simp: logic_subtree_function list_all_iff elim: lp_seg_ground.cases)
  have finite: "lpp_finite_term (cut_tree (logic_embed t))"
    by (simp only: cut_tree_embed; rule lpp_finite_term_eval; rule lpp_finite_term.variable)
  show ?thesis using ng[of t] finite tree occ by (simp add: lpp_finite_instantiation_error_def)
qed

lemma prolog_finite_is_error_step:
  assumes "prolog_is_instantiation_step ''2:is'' s t"
  shows "(cut_state s,cut_state t) \<in> lpp_atomic_source P lpp_builtin_signature lpp_finite_source_builtin"
  using assms
proof (cases rule: prolog_is_instantiation_step.cases)
  case (error e a gs es)
  have outcome: "lpp_finite_is_outcome (cut_tree a) (cut_tree e) LPPBuiltinError"
    using error by (simp add: lpp_finite_is_instantiation_error prolog_public_finite_operand_error)
  have builtin: "lpp_finite_source_builtin ''2:is'' [cut_tree a,cut_tree e] LPPBuiltinError"
    using outcome by (simp add: lpp_finite_source_builtin_def)
  show ?thesis using error lpp_atomic_source.error[where U=lpp_finite_source_builtin, OF builtin, where gs="map cut_igoal gs" and es="cut_state es" and P=P and B=lpp_builtin_signature]
    by simp
qed

theorem prolog_finite_triple_checked_query_with_is_instantiation_errors:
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
    ({(s,t). prolog_defined_call lpp_builtin_signature P s t} \<union> ({(s,t). prolog_failed_head A P s t} \<union> ({(s,t). prolog_successful_head A P s t} \<union> ({(s,t). prolog_is_instantiation_step ''2:is'' s t} \<union> other))))) \<union> {(s,t). prolog_undefined_call lpp_builtin_signature P s t})
    {[LogicGoals [LogicAtom (LAtom q (map logic_embed args))]]}"
  by (rule prolog_finite_triple_checked_query_with_undefined_calls[OF assms(1-5)])
    (auto intro: prolog_finite_is_error_step simulate)

definition prolog_source_integer_signature :: "string prolog_integer_signature" where
  "prolog_source_integer_signature = \<lparr>
    prolog_integer_literal = lpp_integer_name,
    prolog_integer_positive = ''1:prolog_data_2b'',
    prolog_integer_negate = ''1:prolog_data_2d'',
    prolog_integer_add = ''2:prolog_data_2b'',
    prolog_integer_subtract = ''2:prolog_data_2d'',
    prolog_integer_multiply = ''2:prolog_data_2a'',
    prolog_integer_divide = ''2:prolog_data_646976'',
    prolog_integer_modulo = ''2:prolog_data_6d6f64''\<rparr>"

lemma prolog_source_integer_ground:
  "prolog_integer_evaluates prolog_source_integer_signature e n \<Longrightarrow> lp_seg_ground (cut_tree e)"
  by (induct rule: prolog_integer_evaluates.induct) (auto intro: lp_seg_ground.intros)

lemma prolog_source_integer_unique:
  assumes first: "prolog_integer_evaluates prolog_source_integer_signature e n"
    and second: "prolog_integer_evaluates prolog_source_integer_signature e m"
  shows "n=m" using first second
  proof (induction prolog_source_integer_signature e n arbitrary: m rule: prolog_integer_evaluates.induct)
    case (literal n)
    from literal.prems show ?case by (cases rule: prolog_integer_evaluates.cases)
      (auto simp: prolog_source_integer_signature_def dest: lpp_integer_name_injective)
  next
    case (positive a n)
    obtain v where l: "prolog_integer_evaluates prolog_source_integer_signature a v"
      and eq: "m = v" using positive.prems
      by (cases rule: prolog_integer_evaluates.cases) (auto simp: prolog_source_integer_signature_def)
    have nv: "n=v" using positive l by blast
    show ?case by (simp only: eq nv)
  next
    case (negate a n)
    obtain v where l: "prolog_integer_evaluates prolog_source_integer_signature a v"
      and eq: "m = -v" using negate.prems
      by (cases rule: prolog_integer_evaluates.cases) (auto simp: prolog_source_integer_signature_def)
    have nv: "n=v" using negate l by blast
    show ?case by (simp only: eq nv)
  next
    case (add a n b k)
    obtain v w where l: "prolog_integer_evaluates prolog_source_integer_signature a v"
      and r: "prolog_integer_evaluates prolog_source_integer_signature b w"
      and eq: "m = v + w" using add.prems
      by (cases rule: prolog_integer_evaluates.cases) (auto simp: prolog_source_integer_signature_def)
    have nv: "n=v" using add l by blast
    have kw: "k=w" using add r by blast
    show ?case by (simp only: eq nv kw)
  next
    case (subtract a n b k)
    obtain v w where l: "prolog_integer_evaluates prolog_source_integer_signature a v"
      and r: "prolog_integer_evaluates prolog_source_integer_signature b w"
      and eq: "m = v - w" using subtract.prems
      by (cases rule: prolog_integer_evaluates.cases) (auto simp: prolog_source_integer_signature_def)
    have nv: "n=v" using subtract l by blast
    have kw: "k=w" using subtract r by blast
    show ?case by (simp only: eq nv kw)
  next
    case (multiply a n b k)
    obtain v w where l: "prolog_integer_evaluates prolog_source_integer_signature a v"
      and r: "prolog_integer_evaluates prolog_source_integer_signature b w"
      and eq: "m = v * w" using multiply.prems
      by (cases rule: prolog_integer_evaluates.cases) (auto simp: prolog_source_integer_signature_def)
    have nv: "n=v" using multiply l by blast
    have kw: "k=w" using multiply r by blast
    show ?case by (simp only: eq nv kw)
  next
    case (divide a n b k)
    obtain v w where l: "prolog_integer_evaluates prolog_source_integer_signature a v"
      and r: "prolog_integer_evaluates prolog_source_integer_signature b w"
      and eq: "m = v div w" using divide.prems
      by (cases rule: prolog_integer_evaluates.cases) (auto simp: prolog_source_integer_signature_def)
    have nv: "n=v" using divide l by blast
    have kw: "k=w" using divide r by blast
    show ?case by (simp only: eq nv kw)
  next
    case (modulo a n b k)
    obtain v w where l: "prolog_integer_evaluates prolog_source_integer_signature a v"
      and r: "prolog_integer_evaluates prolog_source_integer_signature b w"
      and eq: "m = v mod w" using modulo.prems
      by (cases rule: prolog_integer_evaluates.cases) (auto simp: prolog_source_integer_signature_def)
    have nv: "n=v" using modulo l by blast
    have kw: "k=w" using modulo r by blast
    show ?case by (simp only: eq nv kw)
  qed

lemma prolog_source_integer_symbols:
  "prolog_integer_literal prolog_source_integer_signature n = lpp_integer_name n"
  "prolog_integer_positive prolog_source_integer_signature = ''1:prolog_data_2b''"
  "prolog_integer_negate prolog_source_integer_signature = ''1:prolog_data_2d''"
  "prolog_integer_add prolog_source_integer_signature = ''2:prolog_data_2b''"
  "prolog_integer_subtract prolog_source_integer_signature = ''2:prolog_data_2d''"
  "prolog_integer_multiply prolog_source_integer_signature = ''2:prolog_data_2a''"
  "prolog_integer_divide prolog_source_integer_signature = ''2:prolog_data_646976''"
  "prolog_integer_modulo prolog_source_integer_signature = ''2:prolog_data_6d6f64''"
  by (simp_all add: prolog_source_integer_signature_def)

lemma prolog_native_source_integer:
  "lpp_integer_evaluation t n \<Longrightarrow> prolog_integer_evaluates prolog_source_integer_signature (cut_tree_back t) n"
  by (induct rule: lpp_integer_evaluation.induct)
    (auto simp: lpp_integer_value_def intro: prolog_integer_evaluates.intros[where S=prolog_source_integer_signature,
      simplified prolog_source_integer_symbols])

lemma prolog_public_integer_outcome:
  assumes ev: "prolog_integer_evaluates prolog_source_integer_signature e n"
  shows "lpp_finite_is_outcome a (cut_tree e) (case lpp_integer_unifier a n of
    None \<Rightarrow> LPPBuiltinFailure | Some mu \<Rightarrow> LPPBuiltinSuccess mu)"
proof (cases "\<exists>m. lpp_integer_evaluation (cut_tree e) m")
  case True
  then obtain m where native: "lpp_integer_evaluation (cut_tree e) m" by blast
  have "n=m" by (rule prolog_source_integer_unique[OF ev]) (use prolog_native_source_integer[OF native] in simp)
  then show ?thesis using native by (simp add: lpp_finite_is_integer lpp_integer_is_outcome_exact)
next
  case False
  have same: "lpp_scalar_unifier a (lpp_integer_name n) = lpp_integer_unifier a n"
    by (cases a) (simp_all add: lpp_integer_value_def)
  show ?thesis using False prolog_source_integer_ground[OF ev]
    by (auto simp: lpp_finite_is_outcome_def lpp_finite_instantiation_error_def intro!: exI[of _ "lpp_integer_name n"]
      simp: same)
qed

lemma prolog_ordered_integer_comparison:
  assumes left: "prolog_integer_evaluates prolog_source_integer_signature a n"
    and right: "prolog_integer_evaluates prolog_source_integer_signature b m"
  shows "lpp_finite_compare_outcome c (cut_tree a) (cut_tree b)
    (if lpp_integer_compare c n m then LPPBuiltinSuccess LPIVar else LPPBuiltinFailure)"
proof (cases "(\<exists>i. lpp_integer_evaluation (cut_tree a) i) \<and> (\<exists>j. lpp_integer_evaluation (cut_tree b) j)")
  case True
  then obtain i j where a: "lpp_integer_evaluation (cut_tree a) i"
    and b: "lpp_integer_evaluation (cut_tree b) j" by blast
  have "n=i" by (rule prolog_source_integer_unique[OF left]) (use prolog_native_source_integer[OF a] in simp)
  moreover have "m=j" by (rule prolog_source_integer_unique[OF right]) (use prolog_native_source_integer[OF b] in simp)
  ultimately show ?thesis by (simp add: lpp_finite_comparison_integer[OF a b] lpp_integer_compare_outcome_exact[OF a b])
next
  case False
  with prolog_source_integer_ground[OF left] prolog_source_integer_ground[OF right]
  show ?thesis by (auto simp: lpp_finite_compare_outcome_def)
qed

lemma prolog_public_comparison_error:
  assumes "logic_finite a" "logic_finite b" "\<exists>x. logic_subtree (LVar x) a \<or> logic_subtree (LVar x) b"
  shows "lpp_finite_compare_outcome c (cut_tree a) (cut_tree b) LPPBuiltinError"
proof -
  have finite: "logic_finite t \<Longrightarrow> lpp_finite_term (cut_tree t)" for t
    proof -
    assume "logic_finite t"
    then obtain u where tree: "t = logic_embed u" unfolding logic_finite_def by blast
    show ?thesis unfolding tree by (simp only: cut_tree_embed; rule lpp_finite_term_eval; rule lpp_finite_term.variable)
  qed
  have "prolog_finite_operand_error a \<or> prolog_finite_operand_error b"
    using assms by (auto simp: prolog_finite_operand_error_def)
  with finite[OF assms(1)] finite[OF assms(2)] show ?thesis
    by (auto dest: prolog_public_finite_operand_error simp: lpp_finite_compare_outcome_def
      lpp_finite_compare_error_def lpp_finite_instantiation_error_def)
qed

lemma prolog_encoded_integer_assignment:
  assumes "prolog_integer_assignment prolog_source_integer_signature n a result"
  shows "lpp_integer_unifier (cut_tree a) n = map_option (\<lambda>mu. cut_tree \<circ> mu) result"
proof -
  have sym: "cut_symbol f = LPCUser v \<Longrightarrow> f = LogicUser v" for f v
    by (cases f) auto
  from assms show ?thesis
  by (cases rule: prolog_integer_assignment.cases)
    (auto simp: prolog_source_integer_signature_def lpp_integer_value_def fun_eq_iff fun_upd_def
      o_def dest: sym split: if_splits)
qed

lemma prolog_public_integer_is:
  "prolog_integer_is prolog_source_integer_signature a e out \<Longrightarrow>
    lpp_finite_is_outcome (cut_tree a) (cut_tree e) (case out of None \<Rightarrow> LPPBuiltinFailure
      | Some mu \<Rightarrow> LPPBuiltinSuccess (cut_tree \<circ> mu))"
proof -
  assume "prolog_integer_is prolog_source_integer_signature a e out"
  then obtain n where ev: "prolog_integer_evaluates prolog_source_integer_signature e n"
    and assign: "prolog_integer_assignment prolog_source_integer_signature n a out"
    by (auto simp: prolog_integer_is_def)
  from prolog_public_integer_outcome[OF ev, where a="cut_tree a"]
  show ?thesis by (cases out) (simp_all add: prolog_encoded_integer_assignment[OF assign])
qed

lemma prolog_finite_integer_step:
  assumes "prolog_integer_is_step prolog_source_integer_signature ''2:is'' A s t"
  shows "(cut_state s,cut_state t) \<in> lpp_atomic_source P lpp_builtin_signature lpp_finite_source_builtin"
  using assms
proof (cases rule: prolog_integer_is_step.cases)
  case (success a e mu gs es)
  have builtin: "lpp_finite_source_builtin ''2:is'' [cut_tree a,cut_tree e] (LPPBuiltinSuccess (cut_tree \<circ> mu))"
    using prolog_public_integer_is[OF success(3)] by (simp add: lpp_finite_source_builtin_def)
  from success lpp_atomic_source.success[where U=lpp_finite_source_builtin, OF builtin, where gs="map cut_igoal gs" and es="cut_state es" and P=P and B=lpp_builtin_signature]
  show ?thesis by (simp add: cut_goal_subst map_map o_def)
next
  case (failure a e gs)
  have builtin: "lpp_finite_source_builtin ''2:is'' [cut_tree a,cut_tree e] LPPBuiltinFailure"
    using prolog_public_integer_is[OF failure(2)] by (simp add: lpp_finite_source_builtin_def)
  from failure lpp_atomic_source.failure[where U=lpp_finite_source_builtin, OF builtin, where gs="map cut_igoal gs" and es="cut_state t" and P=P and B=lpp_builtin_signature]
  show ?thesis by simp
next
  case error then show ?thesis by (auto intro: prolog_finite_is_error_step)
qed

theorem prolog_finite_triple_checked_query_with_integer_is:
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
    ({(s,t). prolog_defined_call lpp_builtin_signature P s t} \<union> ({(s,t). prolog_failed_head A P s t} \<union> ({(s,t). prolog_successful_head A P s t} \<union> ({(s,t). prolog_integer_is_step prolog_source_integer_signature ''2:is'' A s t} \<union> other))))) \<union> {(s,t). prolog_undefined_call lpp_builtin_signature P s t})
    {[LogicGoals [LogicAtom (LAtom q (map logic_embed args))]]}"
  by (rule prolog_finite_triple_checked_query_with_undefined_calls[OF assms(1-5)])
    (auto intro: prolog_finite_integer_step simulate)

end
