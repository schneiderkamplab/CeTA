theory Prolog_Dispatch_Spec
  imports Prolog_Execution_Spec
begin

text \<open>Dispatch to a defined user predicate or a profile builtin. An uncaught
existence error at an undefined predicate discards all pending alternatives.\<close>

inductive prolog_dispatch_step where
  ordinary: "prolog_ordinary reserved P s \<Longrightarrow> logic_cut_step A logic_rational P s t \<Longrightarrow>
    prolog_dispatch_step A reserved builtin P s t"
| library: "reserved p \<Longrightarrow> builtin (LogicGoals (LogicAtom (LAtom p ts) # gs) # es) t \<Longrightarrow>
    prolog_dispatch_step A reserved builtin P (LogicGoals (LogicAtom (LAtom p ts) # gs) # es) t"
| undefined: "\<not> reserved p \<Longrightarrow> \<not> (\<exists>args body. (LAtom p args,body) \<in> set P \<and> length args = length ts) \<Longrightarrow>
    prolog_dispatch_step A reserved builtin P (LogicGoals (LogicAtom (LAtom p ts) # gs) # es) []"

definition prolog_dispatch_terminates where
  "prolog_dispatch_terminates A reserved builtin P p modes \<longleftrightarrow>
    \<not> (\<exists>ts run. logic_query (logic_symbol_arity A) (LogicUser p) modes (LAtom (LogicUser p) ts) \<and>
      run 0 = [LogicGoals [LogicAtom (LAtom p (map logic_embed ts))]] \<and>
      (\<forall>n. prolog_dispatch_step A reserved builtin P (run n) (run (Suc n))))"

end
