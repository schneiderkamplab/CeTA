theory TRS_Innermost_Examples
  imports TRS_Innermost_Properties TRS_Standard_Examples
begin
lemma empty_innermost: "trs_innermost_terminates {}"
  by (simp add: trs_innermost_terminates_def no_infinite_steps_def innermost_step_def)

lemma innermost_reduction_decreases:
  "innermost_step {(SFun f [SVar (0::nat)], SVar 0)} s t \<Longrightarrow>
    function_count t < function_count s"
  by (auto simp: innermost_step_def intro: plug_decreases)

lemma reduction_innermost:
  "trs_innermost_terminates {(SFun f [SVar (0::nat)], SVar 0)}"
proof (unfold trs_innermost_terminates_def no_infinite_steps_def, clarify)
  fix ts
  assume steps: "\<forall>i. innermost_step {(SFun f [SVar (0::nat)], SVar 0)} (ts i) (ts (Suc i))"
  have bound: "\<And>n. function_count (ts n) + n \<le> function_count (ts 0)"
  proof -
    fix n
    show "function_count (ts n) + n \<le> function_count (ts 0)"
    proof (induct n)
      case 0
      show ?case by simp
    next
      case (Suc n)
      have "function_count (ts (Suc n)) < function_count (ts n)"
        by (rule innermost_reduction_decreases, rule steps[rule_format])
      then show ?case using Suc by arith
    qed
  qed
  from bound[of "Suc (function_count (ts 0))"] show False by simp
qed

lemma plug_function_not_variable:
  "fo_plug C (SFun f ts) \<noteq> SVar x"
  by (cases C) auto
lemma variable_normal:
  "innermost_normal {(SFun f ts,r)} (SVar x)"
  by (auto simp: innermost_normal_def dest: sym) (metis plug_function_not_variable)

text \<open>A nonground instance is contracted below the root in a signature
without constants. The reducible outer function does not block an inner step.\<close>
lemma innermost_below_root_nonground:
  "innermost_step {(SFun () [SVar (0::nat)], SVar 0)}
    (SFun () [SFun () [SVar 7]]) (SFun () [SVar 7])"
  unfolding innermost_step_def
  apply (rule exI[of _ "SFun () [SVar (0::nat)]"])
  apply (rule exI[of _ "SVar (0::nat)"])
  apply (rule exI[of _ "SMore () [] SHole []"])
  apply (rule exI[of _ "\<lambda>_. SVar (7::nat)"])
  by (simp add: variable_normal)

lemma unary_redex_not_normal:
  "\<not> innermost_normal {(SFun () [SVar (0::nat)],r)} (SFun () [SVar 7])"
  unfolding innermost_normal_def
  apply simp
  apply (rule exI[of _ SHole])
  apply (simp only: fo_plug.simps simp_thms)
  apply (rule exI[of _ "\<lambda>_. SVar (7::nat)"])
  by simp

text \<open>The root instance f(f(x)) fails the proper-subterm test.\<close>
lemma nested_root_blocked:
  "\<not> (\<forall>u\<in>proper_subterms (SFun () [SFun () [SVar (7::nat)]]).
    innermost_normal {(SFun () [SVar (0::nat)], SVar 0)} u)"
  using unary_redex_not_normal[of "SVar (0::nat)"] by auto

lemma innermost_self_loop_no_constants:
  "\<not> trs_innermost_terminates
    {(SFun () [SVar (0::nat)], SFun () [SVar 0])}"
proof -
  let ?t = "SFun () [SVar (0::nat)]"
  have "innermost_step {(?t,?t)} ?t ?t"
    unfolding innermost_step_def
    apply (rule exI[of _ ?t], rule exI[of _ ?t])
    apply (rule exI[of _ SHole], rule exI[of _ SVar])
    by (simp add: variable_normal)
  then show ?thesis unfolding trs_innermost_nontermination_iff
    by (intro exI[of _ "\<lambda>_. ?t"]) simp
qed
text \<open>Arity validity of the rules does not restrict the terms on which
innermost rewriting is defined. A variable rule can contract a malformed term.\<close>
lemma innermost_malformed_instance:
  "trs_problem unary {(SVar (), SVar ())}"
  "\<not> arity_correct unary (SFun () [])"
  "innermost_step {(SVar (), SVar ())} (SFun () []) (SFun () [])"
proof -
  show "trs_problem unary {(SVar (), SVar ())}" by (simp add: trs_problem_def)
  show "\<not> arity_correct unary (SFun () [])" by (simp add: unary_def)
  show "innermost_step {(SVar (), SVar ())} (SFun () []) (SFun () [])"
    unfolding innermost_step_def
    apply (rule exI[of _ "SVar ()"], rule exI[of _ "SVar ()"])
    apply (rule exI[of _ SHole], rule exI[of _ "\<lambda>_. SFun () []"])
    by simp
qed

text \<open>An extra right-side variable can be instantiated by a malformed
term even when the source and both rule sides respect the signature.\<close>
lemma innermost_extra_variable_malformed_target:
  "trs_problem unary {(SFun () [SVar (0::nat)], SVar 1)}"
  "arity_correct unary (SFun () [SVar (0::nat)])"
  "\<not> arity_correct unary (SFun () [])"
  "innermost_step {(SFun () [SVar (0::nat)], SVar 1)}
    (SFun () [SVar 0]) (SFun () [])"
proof -
  show "trs_problem unary {(SFun () [SVar (0::nat)], SVar 1)}"
    by (simp add: trs_problem_def unary_def)
  show "arity_correct unary (SFun () [SVar (0::nat)])" by (simp add: unary_def)
  show "\<not> arity_correct unary (SFun () [])" by (simp add: unary_def)
  show "innermost_step {(SFun () [SVar (0::nat)], SVar 1)}
      (SFun () [SVar 0]) (SFun () [])"
    unfolding innermost_step_def
    apply (rule exI[of _ "SFun () [SVar (0::nat)]"], rule exI[of _ "SVar (1::nat)"])
    apply (rule exI[of _ SHole], rule exI[of _ "\<lambda>x. if x = 0 then SVar (0::nat) else SFun () []"])
    by (simp add: variable_normal)
qed
end
