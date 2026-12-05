theory Prolog_Undefined
  imports "Category_Specifications.Prolog_Dispatch_Spec"
begin

theorem prolog_undefined_terminates:
  assumes ordinary: "\<not> reserved q"
    and missing: "\<not> (\<exists>args body. (LAtom q args,body) \<in> set P \<and> length args = length modes)"
  shows "prolog_dispatch_terminates A reserved builtin P q modes"
proof (unfold prolog_dispatch_terminates_def, rule notI)
  assume "\<exists>ts run. logic_query (logic_symbol_arity A) (LogicUser q) modes (LAtom (LogicUser q) ts) \<and>
    run 0 = [LogicGoals [LogicAtom (LAtom q (map logic_embed ts))]] \<and>
    (\<forall>n. prolog_dispatch_step A reserved builtin P (run n) (run (Suc n)))"
  then obtain ts run where query: "logic_query (logic_symbol_arity A) (LogicUser q) modes (LAtom (LogicUser q) ts)"
    and initial: "run 0 = [LogicGoals [LogicAtom (LAtom q (map logic_embed ts))]]"
    and step: "\<And>n. prolog_dispatch_step A reserved builtin P (run n) (run (Suc n))" by blast
  have len: "length ts = length modes" using query by (simp add: logic_query_def)
  have stopped: "run (Suc 0) = []" using step[of 0, unfolded initial]
    by (cases rule: prolog_dispatch_step.cases) (use ordinary missing len in auto)
  have empty: "\<not> logic_cut_step A logic_rational P [] t" for t
    by (auto elim: logic_cut_step.cases)
  show False using step[of "Suc 0", unfolded stopped]
    by (cases rule: prolog_dispatch_step.cases) (use empty in auto)
qed

end
