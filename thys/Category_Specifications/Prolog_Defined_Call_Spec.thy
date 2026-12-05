theory Prolog_Defined_Call_Spec
  imports LP_Cut_Spec_Base
begin

inductive prolog_defined_call where
  call: "(f,length ts) \<notin> reserved \<Longrightarrow> logic_slice P f (length ts) \<noteq> [] \<Longrightarrow>
    logic_fresh_mark m (LogicGoals (LogicAtom (LAtom f ts)#gs)#es) \<Longrightarrow>
    prolog_defined_call reserved P (LogicGoals (LogicAtom (LAtom f ts)#gs)#es)
      (map (\<lambda>c. LogicClause (LogicAtom (LAtom f ts)#gs) c m) (logic_slice P f (length ts)) @ LogicBarrier m#es)"

inductive prolog_undefined_call where
  abort: "(f,length ts) \<notin> reserved \<Longrightarrow> logic_slice P f (length ts) = [] \<Longrightarrow>
    prolog_undefined_call reserved P (LogicGoals (LogicAtom (LAtom f ts)#gs)#es) []"

end
