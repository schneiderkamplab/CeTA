theory TRS_Conditional_Examples
  imports TRS_Conditional_Operational_Properties TRS_Standard_Examples
begin
lemma empty_conditional_success:
  assumes "conditional_success {} g"
  shows "case g of CStep s t \<Rightarrow> False | CReach s t \<Rightarrow> s=t"
  using assms by (induct rule: conditional_success.induct)
    (erule conditional_inference.cases; auto)
lemma empty_ordinary_terminates: "trs_conditional_terminates {}"
  using empty_conditional_success[of "CStep _ _"]
  by (auto simp: trs_conditional_terminates_def no_infinite_steps_def conditional_step_def)

text \<open>The circular condition a reaches b never succeeds. Thus there are
no completed rewrites, although evaluation can repeatedly call itself.\<close>
abbreviation ca :: "(bool,nat) fo_term" where "ca \<equiv> SFun False []"
abbreviation cb :: "(bool,nat) fo_term" where "cb \<equiv> SFun True []"
definition circular_rules where "circular_rules = {((ca,cb),[(ca,cb)])}"
definition constants :: "bool arity" where "constants f = 0"
lemma circular_success:
  assumes "conditional_success circular_rules g"
  shows "case g of CStep s t \<Rightarrow> False | CReach s t \<Rightarrow> s=t"
  using assms by (induct rule: conditional_success.induct)
    (erule conditional_inference.cases; auto simp: circular_rules_def)
lemma circular_ordinary_terminates:
  "trs_conditional_terminates circular_rules"
  using circular_success[of "CStep _ _"]
  by (auto simp: trs_conditional_terminates_def no_infinite_steps_def conditional_step_def)
lemma circular_call:
  "conditional_evaluation_step circular_rules (CStep ca cb) (CReach ca cb)"
proof -
  have inf: "conditional_inference circular_rules (CStep ca cb) [CReach ca cb]"
    using conditional_inference.rule[of ca cb "[(ca,cb)]" circular_rules SHole SVar]
    by (simp add: circular_rules_def constants_def substitution_correct_def)
  show ?thesis unfolding conditional_evaluation_step_def
    by (intro exI[of _ "[CReach ca cb]"] exI[of _ 0]) (simp add: inf)
qed
lemma circular_reach:
  "conditional_evaluation_step circular_rules (CReach ca cb) (CStep ca cb)"
  unfolding conditional_evaluation_step_def
  by (intro exI[of _ "[CStep ca cb, CReach cb cb]"] exI[of _ 0] conjI;
    (rule conditional_inference.transitive; simp add: constants_def | simp add: constants_def))
lemma circular_operational_nontermination:
  "\<not> trs_conditional_operationally_terminates circular_rules"
  unfolding trs_conditional_operational_nontermination_iff
  by (intro exI[of _ "\<lambda>i. if even i then CReach ca cb else CStep ca cb"] allI)
    (simp add: circular_call circular_reach)
lemma circular_valid: "conditional_problem constants circular_rules"
  by (simp add: conditional_problem_def circular_rules_def constants_def)

lemma unconditional_instance:
  assumes "((l,r),[]) \<in> R"
  shows "conditional_step R (fo_plug C (fo_subst sigma l)) (fo_plug C (fo_subst sigma r))"
  unfolding conditional_step_def
  by (rule conditional_success.derive[OF conditional_inference.rule[OF assms]]) simp
lemma standard_step_is_unconditional:
  "fo_step A R s t \<Longrightarrow> conditional_step ((\<lambda>(l,r). ((l,r),[])) ` R) s t"
  unfolding fo_step_def by (auto intro: unconditional_instance)
lemma unary_conditional_loop:
  "\<not> trs_conditional_terminates
    {((SFun () [SVar (0::nat)],SFun () [SVar 0]),[])}"
proof -
  have step: "conditional_step {((SFun () [SVar (0::nat)],SFun () [SVar 0]),[])}
      (SFun () [SVar 0]) (SFun () [SVar 0])"
    using unconditional_instance[where R="{((SFun () [SVar (0::nat)],SFun () [SVar 0]),[])}"
      and l="SFun () [SVar (0::nat)]" and r="SFun () [SVar (0::nat)]" and C=SHole and sigma=SVar]
    by simp
  show ?thesis unfolding trs_conditional_nontermination_iff
    by (intro exI[of _ "\<lambda>_. SFun () [SVar (0::nat)]"]) (simp add: step)
qed
lemma malformed_reflexive_condition:
  "\<not> arity_correct unary (SFun () [])"
  "conditional_success R (CReach (SFun () []) (SFun () []))"
  by (simp add: unary_def) (rule conditional_reach_reflexive)

text \<open>A genuine condition can succeed without taking a step. The rewrite
then occurs below the root with a nonground substitution, over the shared unary
signature with no constants.\<close>
abbreviation guarded_reduction :: "(unit,nat) conditional_rule set" where
  "guarded_reduction \<equiv> {((SFun () [SVar 0],SVar 0),[(SVar 0,SVar 0)])}"
lemma conditional_below_root_nonground:
  "conditional_step guarded_reduction
    (SFun () [SFun () [SVar 7]]) (SFun () [SVar 7])"
proof -
  have success: "conditional_success guarded_reduction (CReach (SVar 7) (SVar 7))"
    by (rule conditional_success.derive[where gs="[]"];
      (rule conditional_inference.reflexive; simp | simp))
  have inf: "conditional_inference guarded_reduction
    (CStep (SFun () [SFun () [SVar 7]]) (SFun () [SVar 7])) [CReach (SVar 7) (SVar 7)]"
    using conditional_inference.rule[of "SFun () [SVar 0]" "SVar 0"
      "[(SVar 0,SVar 0)]" guarded_reduction "SMore () [] SHole []" "\<lambda>_. SVar 7"]
    by (simp add: unary_def substitution_correct_def)
  show ?thesis unfolding conditional_step_def
    by (rule conditional_success.derive[OF inf]) (simp add: success)
qed
lemma conditional_reduction_decreases:
  assumes "conditional_step guarded_reduction s t"
  shows "function_count t < function_count s"
proof -
  obtain gs where "conditional_inference guarded_reduction (CStep s t) gs"
    using assms unfolding conditional_step_def by (cases rule: conditional_success.cases) auto
  then show ?thesis by (cases rule: conditional_inference.cases) (auto intro: plug_decreases)
qed
lemma conditional_reduction_terminates:
  "trs_conditional_terminates guarded_reduction"
proof (unfold trs_conditional_terminates_def no_infinite_steps_def, clarify)
  fix ts
  assume steps: "\<forall>i. conditional_step guarded_reduction (ts i) (ts (Suc i))"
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
        by (rule conditional_reduction_decreases, rule steps[rule_format])
      then show ?case using Suc by arith
    qed
  qed
  from bound[of "Suc (function_count (ts 0))"] show False by simp
qed

lemma malformed_conditional_context_and_instance:
  "conditional_step guarded_reduction
    (SFun () [SVar 7, SFun () [SFun () []]]) (SFun () [SVar 7, SFun () []])"
proof -
  have inf: "conditional_inference guarded_reduction
    (CStep (SFun () [SVar 7, SFun () [SFun () []]]) (SFun () [SVar 7, SFun () []]))
    [CReach (SFun () []) (SFun () [])]"
    using conditional_inference.rule[of "SFun () [SVar 0]" "SVar 0"
      "[(SVar 0,SVar 0)]" guarded_reduction "SMore () [SVar 7] SHole []" "\<lambda>_. SFun () []"] by simp
  show ?thesis unfolding conditional_step_def
    by (rule conditional_success.derive[OF inf]) (simp add: conditional_reach_reflexive)
qed

lemma empty_evaluation_shape:
  assumes "conditional_evaluation_step {} g h"
  shows "\<exists>s t u. g=CReach s t \<and> h=CStep s u"
proof -
  obtain gs i where inf: "conditional_inference {} g gs" and idx: "i < length gs"
    and pre: "\<And>j. j<i \<Longrightarrow> conditional_success {} (gs!j)" and h: "h=gs!i"
    using assms by (auto simp: conditional_evaluation_step_def)
  from inf show ?thesis
  proof cases
    case (reflexive s)
    with idx show ?thesis by simp
  next
    case (transitive s t u)
    have cases: "i=0 \<or> i=1" using idx transitive by auto
    have "i \<noteq> 1"
    proof
      assume "i=1"
      then have "conditional_success {} (CStep s u)" using pre[of 0] transitive by simp
      from empty_conditional_success[OF this] show False by simp
    qed
    with cases transitive h show ?thesis by auto
  next
    case (rule l r cs C sigma)
    then show ?thesis by simp
  qed
qed
lemma empty_operational_terminates:
  "trs_conditional_operationally_terminates ({} :: ('f,'v) conditional_rule set)"
proof (rule ccontr)
  assume "\<not> trs_conditional_operationally_terminates ({} :: ('f,'v) conditional_rule set)"
  then obtain gs :: "nat \<Rightarrow> ('f,'v) conditional_goal" where steps: "\<And>i. conditional_evaluation_step {} (gs i) (gs (Suc i))"
    by (auto simp: trs_conditional_operational_nontermination_iff)
  from empty_evaluation_shape[OF steps[of 0]] empty_evaluation_shape[OF steps[of 1]]
  show False by auto
qed
end
