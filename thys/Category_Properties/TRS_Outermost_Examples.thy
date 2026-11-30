theory TRS_Outermost_Examples
  imports TRS_Outermost_Properties TRS_Standard_Examples
begin
lemma outermost_empty_terminates: "trs_outermost_terminates {}"
  by (simp add: trs_outermost_terminates_def no_infinite_steps_def outermost_step_def)

lemma outermost_reduction_decreases:
  "outermost_step {(SFun f [SVar (0::nat)], SVar 0)} s t \<Longrightarrow>
    function_count t < function_count s"
  by (auto simp: outermost_step_def intro: plug_decreases)

lemma outermost_reduction_terminates:
  "trs_outermost_terminates {(SFun f [SVar (0::nat)], SVar 0)}"
proof (unfold trs_outermost_terminates_def no_infinite_steps_def, clarify)
  fix ts
  assume steps: "\<forall>i. outermost_step {(SFun f [SVar (0::nat)], SVar 0)} (ts i) (ts (Suc i))"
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
        by (rule outermost_reduction_decreases, rule steps[rule_format])
      then show ?case using Suc by arith
    qed
  qed
  from bound[of "Suc (function_count (ts 0))"] show False by simp
qed

lemma outermost_self_loop:
  "\<not> trs_outermost_terminates {(t,t)}"
proof -
  have sub: "fo_subst SVar t = t"
    by (induct t) (auto simp: map_idI)
  have step: "outermost_step {(t,t)} t t"
    using outermost_root_step[where R="{(t,t)}" and l=t and r=t and sigma=SVar] sub by simp
  show ?thesis unfolding trs_outermost_nontermination_iff
    by (intro exI[of _ "\<lambda>_. t"]) (simp add: step)
qed
lemma outermost_without_constants:
  "\<not> trs_outermost_terminates {(SFun () [SVar (7::nat)], SFun () [SVar 7])}"
  by (rule outermost_self_loop)
lemma outermost_variable_rule_without_constants:
  "\<not> trs_outermost_terminates {(SVar (0::nat), SVar 0)}"
  by (rule outermost_self_loop)

text \<open>Valid rules can rewrite terms outside the signature.\<close>
lemma outermost_malformed_instance:
  "trs_problem unary {(SVar (), SVar ())}"
  "\<not> arity_correct unary (SFun () [])"
  "outermost_step {(SVar (), SVar ())} (SFun () []) (SFun () [])"
proof -
  show "trs_problem unary {(SVar (), SVar ())}" by (simp add: trs_problem_def)
  show "\<not> arity_correct unary (SFun () [])" by (simp add: unary_def)
  show "outermost_step {(SVar (), SVar ())} (SFun () []) (SFun () [])"
    using outermost_root_step[where R="{(SVar (), SVar ())}" and l="SVar ()" and r="SVar ()"
      and sigma="\<lambda>_. SFun () []"] by simp
qed

text \<open>An extra right-side variable can introduce a malformed target
from a correct source. Neither substitution nor endpoint guards are implicit.\<close>
lemma outermost_extra_variable_malformed_target:
  "trs_problem unary {(SFun () [SVar (0::nat)], SVar 1)}"
  "arity_correct unary (SFun () [SVar (0::nat)])"
  "\<not> arity_correct unary (SFun () [])"
  "outermost_step {(SFun () [SVar (0::nat)], SVar 1)}
    (SFun () [SVar 0]) (SFun () [])"
proof -
  show "trs_problem unary {(SFun () [SVar (0::nat)], SVar 1)}"
    by (simp add: trs_problem_def unary_def)
  show "arity_correct unary (SFun () [SVar (0::nat)])" by (simp add: unary_def)
  show "\<not> arity_correct unary (SFun () [])" by (simp add: unary_def)
  show "outermost_step {(SFun () [SVar (0::nat)], SVar 1)}
      (SFun () [SVar 0]) (SFun () [])"
    using outermost_root_step[where R="{(SFun () [SVar (0::nat)], SVar 1)}"
      and l="SFun () [SVar (0::nat)]" and r="SVar (1::nat)"
      and sigma="\<lambda>x. if x = 0 then SVar (0::nat) else SFun () []"] by simp
qed

text \<open>With f(x) to x, the redex f(f(y)) at the root blocks selecting
its inner f(y). Outermost does not mean an arbitrary rewrite step.\<close>
lemma outermost_root_blocks_inner:
  "\<not> outermost_above {(SFun () [SVar (0::nat)], SVar 0)}
    (SMore () [] SHole []) (SFun () [SVar 7])"
proof -
  have "outermost_root_redex {(SFun () [SVar (0::nat)], SVar 0)}
      (SFun () [SFun () [SVar 7]])"
    unfolding outermost_root_redex_def
    apply (rule exI[of _ "SFun () [SVar (0::nat)]"])
    apply (rule exI[of _ "SVar (0::nat)"])
    apply (rule exI[of _ "\<lambda>_::nat. SFun () [SVar (7::nat)]"])
    by simp
  then show ?thesis by simp
qed
text \<open>A different head above a self-loop does not block its contraction.
The context and substitution may be nonground.\<close>
lemma outermost_below_root:
  "outermost_step
    {(SFun False [SVar (0::nat)], SFun False [SVar 0])}
    (SFun True [SFun False [SVar 7]]) (SFun True [SFun False [SVar 7]])"
  unfolding outermost_step_def
  apply (rule exI[of _ "SFun False [SVar (0::nat)]"])
  apply (rule exI[of _ "SFun False [SVar (0::nat)]"])
  apply (rule exI[of _ "SMore True [] SHole []"])
  apply (rule exI[of _ "\<lambda>_. SVar (7::nat)"])
  by (simp add: outermost_root_redex_def)

text \<open>A malformed surrounding context is allowed as long as its strict
ancestors do not match a rule left side.\<close>
lemma outermost_malformed_context:
  "\<not> arity_correct (\<lambda>_::bool. 1) (SFun True [SVar (7::nat), SFun False [SVar 7]])"
  "outermost_step {(SFun False [SVar (0::nat)], SFun False [SVar 0])}
    (SFun True [SVar 7, SFun False [SVar 7]]) (SFun True [SVar 7, SFun False [SVar 7]])"
proof -
  show "\<not> arity_correct (\<lambda>_::bool. 1) (SFun True [SVar (7::nat), SFun False [SVar 7]])"
    by simp
  show "outermost_step {(SFun False [SVar (0::nat)], SFun False [SVar 0])}
      (SFun True [SVar 7, SFun False [SVar 7]]) (SFun True [SVar 7, SFun False [SVar 7]])"
    unfolding outermost_step_def
    apply (rule exI[of _ "SFun False [SVar (0::nat)]"], rule exI[of _ "SFun False [SVar (0::nat)]"])
    apply (rule exI[of _ "SMore True [SVar (7::nat)] SHole []"], rule exI[of _ "\<lambda>_. SVar (7::nat)"])
    by (simp add: outermost_root_redex_def)
qed
end
