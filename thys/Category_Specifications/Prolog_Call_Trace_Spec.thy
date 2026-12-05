theory Prolog_Call_Trace_Spec
  imports Prolog_Execution_Spec
begin

record 'f prolog_library_signature =
  prolog_empty_list :: "'f"
  prolog_cons :: "'f"
  prolog_is_list :: "'f"
  prolog_probe :: "'f \<Rightarrow> bool option"

inductive prolog_proper_list where
  nil: "prolog_proper_list L (LFun (LogicUser (prolog_empty_list L)) [])"
| cons: "prolog_proper_list L t \<Longrightarrow> prolog_proper_list L (LFun (LogicUser (prolog_cons L)) [h,t])"

inductive prolog_call_trace_step where
  base: "prolog_execution_step A reserved S P s t \<Longrightarrow> prolog_call_trace_step A reserved S L P s t"
| list_success: "prolog_proper_list L v \<Longrightarrow> prolog_call_trace_step A reserved S L P
    (LogicGoals (LogicAtom (LAtom (prolog_is_list L) [v]) # gs) # es) (LogicGoals gs # es)"
| list_failure: "\<not> prolog_proper_list L v \<Longrightarrow> prolog_call_trace_step A reserved S L P
    (LogicGoals (LogicAtom (LAtom (prolog_is_list L) [v]) # gs) # es) es"
| probe: "prolog_probe L f = Some keep \<Longrightarrow> logic_fresh_mark m (LogicGoals gs # es) \<Longrightarrow>
    logic_fresh_mark n (LogicBarrier m # LogicGoals gs # es) \<Longrightarrow>
    prolog_call_trace_step A reserved S L P
      (LogicGoals (LogicAtom (LAtom f [LFun (LogicUser g) args]) # gs) # es)
      (LogicGoals (LogicAtom (LAtom g args) # LogicCut m # (if keep then LogicSuccess else LogicFailure) # gs)
       # LogicBarrier n # LogicGoals ((if keep then LogicFailure else LogicSuccess) # gs) # LogicBarrier m # es)"

definition prolog_call_trace_terminates where
  "prolog_call_trace_terminates A reserved S L P p modes \<longleftrightarrow>
    \<not> (\<exists>ts run. logic_query (logic_symbol_arity A) (LogicUser p) modes (LAtom (LogicUser p) ts) \<and>
      run 0 = [LogicGoals [LogicAtom (LAtom p (map logic_embed ts))]] \<and>
      (\<forall>n. prolog_call_trace_step A reserved S L P (run n) (run (Suc n))))"

end
