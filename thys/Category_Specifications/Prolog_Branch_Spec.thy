theory Prolog_Branch_Spec
  imports LP_Cut_Spec_Base
begin

inductive prolog_branch_goals where
  atom: "prolog_branch_goals (LFun (LogicUser f) ts) [LogicAtom (LAtom f ts)]"
| conjunction: "prolog_branch_goals a as \<Longrightarrow> prolog_branch_goals b bs \<Longrightarrow>
    prolog_branch_goals (LFun LogicComma [a,b]) (as@bs)"
| unify: "prolog_branch_goals (LFun LogicEquals [a,b]) [LogicUnify a b]"
| success: "prolog_branch_goals (LFun LogicTrue []) [LogicSuccess]"
| failure: "prolog_branch_goals (LFun LogicFail []) [LogicFailure]"

inductive prolog_branch_step where
  choice: "f \<noteq> LogicUser arrow \<or> length ts \<noteq> 2 \<Longrightarrow>
    prolog_branch_goals (LFun f ts) ls \<Longrightarrow> prolog_branch_goals b rs \<Longrightarrow>
    prolog_branch_step semicolon arrow (LogicGoals (LogicAtom (LAtom semicolon [LFun f ts,b])#gs)#es)
      (LogicGoals (ls@gs)#LogicGoals (rs@gs)#es)"
| conditional: "prolog_branch_goals c cs \<Longrightarrow> prolog_branch_goals y ys \<Longrightarrow> prolog_branch_goals n ns \<Longrightarrow>
    s = LogicGoals (LogicAtom (LAtom semicolon [LFun (LogicUser arrow) [c,y],n])#gs)#es \<Longrightarrow>
    logic_fresh_mark m s \<Longrightarrow> logic_fresh_mark k (LogicBarrier m#s) \<Longrightarrow>
    prolog_branch_step semicolon arrow s
      (LogicGoals (cs@LogicCut m#(ys@gs))#LogicBarrier k#LogicGoals (ns@gs)#LogicBarrier m#es)"

end
