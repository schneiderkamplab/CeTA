theory Prolog_Execution_Spec
  imports Prolog_Numeric_Execution_Spec LP_Cut_Rational_Spec
begin

fun prolog_ordinary where
  "prolog_ordinary reserved P (LogicGoals (LogicAtom (LAtom p ts) # gs) # es) =
    (\<not> reserved p \<and> (\<exists>args body. (LAtom p args,body) \<in> set P \<and> length args = length ts))"
| "prolog_ordinary reserved P _ = True"

text \<open>Execution rules for ordinary control and the numeric builtins used by
the Binary64 witnesses, with rational-tree resolution for ordinary calls.\<close>
inductive prolog_execution_step where
  ordinary: "prolog_ordinary reserved P s \<Longrightarrow> logic_cut_step A logic_rational P s t \<Longrightarrow>
    prolog_execution_step A reserved S P s t"
| numeric: "prolog_numeric_step S s t \<Longrightarrow> prolog_execution_step A reserved S P s t"

definition prolog_execution_terminates where
  "prolog_execution_terminates A reserved S P p modes \<longleftrightarrow>
    \<not> (\<exists>ts run. logic_query (logic_symbol_arity A) (LogicUser p) modes (LAtom (LogicUser p) ts) \<and>
      run 0 = [LogicGoals [LogicAtom (LAtom p (map logic_embed ts))]] \<and>
      (\<forall>n. prolog_execution_step A reserved S P (run n) (run (Suc n))))"

end
