theory Prolog_Head_Match_Spec
  imports LP_Cut_Spec_Base
begin

definition prolog_common_instance where
  "prolog_common_instance A a b \<longleftrightarrow> (\<exists>s r.
    logic_substitution_in (\<lambda>t. logic_tree_arity_correct (logic_symbol_arity A) t \<and> logic_rational t) s \<and>
    logic_substitution_in (\<lambda>t. logic_tree_arity_correct (logic_symbol_arity A) t \<and> logic_rational t) r \<and>
    logic_subst s a = logic_subst r b)"

inductive prolog_failed_head where
  backtrack: "c < length P \<Longrightarrow> fst (P!c) = LAtom h us \<Longrightarrow>
    logic_tree_arity_correct (logic_symbol_arity A) (LFun (LogicUser f) ts) \<Longrightarrow>
    logic_rational (LFun (LogicUser f) ts) \<Longrightarrow>
    logic_tree_arity_correct (logic_symbol_arity A) (logic_embed (SFun (LogicUser h) us)) \<Longrightarrow>
    \<not> prolog_common_instance A (LFun (LogicUser f) ts) (logic_embed (SFun (LogicUser h) us)) \<Longrightarrow>
    prolog_failed_head A P (LogicClause (LogicAtom (LAtom f ts)#gs) c m#es) es"

end
