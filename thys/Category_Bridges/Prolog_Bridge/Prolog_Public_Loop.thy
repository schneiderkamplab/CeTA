theory Prolog_Public_Loop
  imports "Category_Specifications.Prolog_Execution_Spec"
begin

text \<open>Repeating a checked loop can grow the stack of saved alternatives.
Its endpoints need only belong to the same set of repeatable states. Each
repetition must contain at least one actual execution step.\<close>

lemma prolog_recurrent_execution:
  assumes initial: "rtranclp R s core" and member: "core \<in> C"
    and repeat: "\<And>x. x \<in> C \<Longrightarrow> \<exists>y\<in>C. tranclp R x y"
  shows "\<exists>run. run 0 = s \<and> (\<forall>n. R (run n) (run (Suc n)))"
proof -
  let ?live = "\<lambda>x. \<exists>y\<in>C. rtranclp R x y"
  have advance: "\<exists>z. ?live z \<and> R x z" if live: "?live x" for x
  proof -
    obtain y where y: "y \<in> C" "rtranclp R x y" using live by blast
    obtain w where w: "w \<in> C" "tranclp R y w" using repeat[OF y(1)] by blast
    have path: "tranclp R x w" using y(2) w(2) by (rule rtranclp_tranclp_tranclp)
    from tranclpD[OF path] obtain z where "R x z" "rtranclp R z w" by blast
    with w(1) show ?thesis by blast
  qed
  let ?P = "\<lambda>n x. ?live x \<and> (n = (0::nat) \<longrightarrow> x = s)"
  have start: "\<exists>x. ?P 0 x" using initial member by blast
  have successor: "\<exists>y. ?P (Suc n) y \<and> R x y" if "?P n x" for x n
    using that advance by auto
  obtain run where run: "\<forall>n. ?P n (run n) \<and> R (run n) (run (Suc n))"
    using dependent_nat_choice[where Q="\<lambda>_ x y. R x y", OF start successor] by blast
  show ?thesis by (rule exI[of _ run]; use run spec[OF run, of 0] in auto)
qed

theorem prolog_public_loop_nontermination:
  assumes query: "logic_query (logic_symbol_arity A) (LogicUser p) modes (LAtom (LogicUser p) ts)"
    and initial: "rtranclp (prolog_execution_step A reserved sig P)
      [LogicGoals [LogicAtom (LAtom p (map logic_embed ts))]] core"
    and member: "core \<in> C"
    and repeat: "\<And>x. x \<in> C \<Longrightarrow> \<exists>y\<in>C. tranclp (prolog_execution_step A reserved sig P) x y"
  shows "\<not> prolog_execution_terminates A reserved sig P p modes"
  using prolog_recurrent_execution[OF initial member repeat] query
  unfolding prolog_execution_terminates_def by blast

end
