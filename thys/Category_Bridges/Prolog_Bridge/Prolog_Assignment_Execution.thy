theory Prolog_Assignment_Execution
  imports Prolog_Comparison_Execution
begin

fun prolog_ranked_symbol where
  "prolog_ranked_symbol (LPCUser f) n = LogicUser (f,n)"
| "prolog_ranked_symbol LPCBang n = LogicBang"
| "prolog_ranked_symbol LPCComma n = LogicComma"
| "prolog_ranked_symbol LPCEquals n = LogicEquals"
| "prolog_ranked_symbol LPCTruth n = LogicTrue"
| "prolog_ranked_symbol LPCFailure n = LogicFail"
| "prolog_ranked_symbol LPCCallSymbol n = LogicCall"

fun prolog_public_term where
  "prolog_public_term (Var x) = SVar x"
| "prolog_public_term (Fun f ts) = SFun (prolog_ranked_symbol f (length ts)) (map prolog_public_term ts)"

lemma prolog_public_scalar:
  "prolog_public_term (lpp_machine_term v) =
    prolog_expression_source prolog_ranked_signature (PrologLiteral (prolog_scalar_of_machine v))"
  by (cases v) (simp_all add: prolog_ranked_signature_def lpp_integer_term_def)

lemma prolog_public_expression:
  "prolog_represents_expression a e \<Longrightarrow> prolog_public_term a = prolog_expression_source prolog_ranked_signature e"
  by (induct rule: prolog_represents_expression.induct)
    (simp_all add: prolog_public_scalar prolog_ranked_signature_def)

lemma prolog_literal_match:
  "logic_embed (prolog_public_term (Fun f ts)) =
     logic_embed (prolog_public_term (lpp_machine_term v)) \<longleftrightarrow> Fun f ts = lpp_machine_term v"
  by (cases f; cases ts; cases v; simp add: lpp_integer_term_def)

definition prolog_assignment_target where
  "prolog_assignment_target a v gs es = (case a of
    Var x \<Rightarrow> LogicGoals (map (logic_goal_map (logic_subst (\<lambda>y.
      if y=x then logic_embed (prolog_public_term (lpp_machine_term v)) else LVar y))) gs)#es
    | Fun f ts \<Rightarrow> if a=lpp_machine_term v then LogicGoals gs#es else es)"

lemma prolog_assignment_execution:
  assumes eval: "prolog_evaluate e = Some (prolog_scalar_of_machine v)"
  shows "prolog_numeric_step prolog_ranked_signature
    (LogicGoals (LogicAtom (LAtom (''2:is'',2) [logic_embed (prolog_public_term a),
     logic_embed (prolog_expression_source prolog_ranked_signature e)])#gs)#es)
    (prolog_assignment_target a v gs es)"
proof (cases a)
  case (Var x)
  show ?thesis using prolog_numeric_step.assign_var[OF eval, where S=prolog_ranked_signature and x=x and gs=gs and es=es]
    by (simp add: Var prolog_assignment_target_def prolog_public_scalar prolog_ranked_signature_def cong: if_cong)
next
  case (Fun f ts)
  show ?thesis
  proof (cases "a = lpp_machine_term v")
    case True
    have tgt: "prolog_assignment_target a v gs es = LogicGoals gs#es"
      by (cases v; simp add: True prolog_assignment_target_def lpp_integer_term_def)
    show ?thesis unfolding tgt
      using prolog_numeric_step.assign_equal[OF eval, where S=prolog_ranked_signature and gs=gs and es=es]
      by (simp add: True prolog_public_scalar prolog_ranked_signature_def)
  next
    case False
    let ?T = "LFun (prolog_ranked_symbol f (length ts)) (map logic_embed (map prolog_public_term ts))"
    have neq: "?T \<noteq> logic_embed (prolog_expression_source prolog_ranked_signature (PrologLiteral (prolog_scalar_of_machine v)))"
      using prolog_literal_match[of f ts v] False by (simp only: Fun prolog_public_scalar prolog_public_term.simps logic_embed.simps; blast)
    have tgt: "prolog_assignment_target a v gs es = es"
      by (simp add: Fun prolog_assignment_target_def False[unfolded Fun])
    show ?thesis unfolding tgt
      using prolog_numeric_step.assign_fail[OF eval neq, where gs=gs and es=es]
      by (simp add: Fun prolog_ranked_signature_def)
  qed
qed

lemma prolog_checked_assignment_execution:
  assumes step: "lpp_machine_no_step fuel P (LPCGoals (LPCAtom (Fun (LPCUser f) [a,b])#gs)#es)
    (LPPMIs expr) successor_stack"
  obtains e v where "f = ''2:is''" "prolog_public_term b = prolog_expression_source prolog_ranked_signature e"
    "lpp_machine_evaluate expr = Some v"
    "prolog_numeric_step prolog_ranked_signature
      (LogicGoals (LogicAtom (LAtom (f,2) [logic_embed (prolog_public_term a),logic_embed (prolog_public_term b)])#public_goals)#public_saved)
      (prolog_assignment_target a v public_goals public_saved)"
    "successor_stack = (case lpp_machine_unifier a v of None \<Rightarrow> es
      | Some mu \<Rightarrow> LPCGoals (map (lp_cut_map (\<lambda>t. t\<cdot>mu)) gs)#es)"
proof -
  from step obtain v where name: "f = ''2:is''" and b: "b = lpp_machine_expression_term expr"
    and eval: "lpp_machine_evaluate expr = Some v"
    and successor_stack: "successor_stack = (case lpp_machine_unifier a v of None \<Rightarrow> es
      | Some mu \<Rightarrow> LPCGoals (map (lp_cut_map (\<lambda>t. t\<cdot>mu)) gs)#es)"
    by (auto split: option.splits)
  obtain e where read: "prolog_public_term b = prolog_expression_source prolog_ranked_signature e"
    and evaluated: "prolog_evaluate e = Some (prolog_scalar_of_machine v)"
    using prolog_evaluated_expression[OF eval] prolog_public_expression b by blast
  show thesis by (rule that[OF name read eval _ successor_stack])
    (simp only: name read; rule prolog_assignment_execution[OF evaluated])
qed

end
