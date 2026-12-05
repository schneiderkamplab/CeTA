theory Prolog_Head_Match_Spec
  imports LP_Cut_Spec_Base
begin

definition prolog_common_instance where
  "prolog_common_instance A a b \<longleftrightarrow> (\<exists>s r.
    logic_substitution_in (\<lambda>t. logic_tree_arity_correct (logic_symbol_arity A) t \<and> logic_rational t) s \<and>
    logic_substitution_in (\<lambda>t. logic_tree_arity_correct (logic_symbol_arity A) t \<and> logic_rational t) r \<and>
    logic_subst s a = logic_subst r b)"

definition prolog_unifiable where
  "prolog_unifiable A a b \<longleftrightarrow> (\<exists>s.
    logic_substitution_in (\<lambda>t. logic_tree_arity_correct (logic_symbol_arity A) t \<and> logic_rational t) s \<and>
    logic_subst s a = logic_subst s b)"

inductive prolog_unification_failure where
  backtrack: "logic_tree_arity_correct (logic_symbol_arity A) a \<Longrightarrow> logic_rational a \<Longrightarrow>
    logic_tree_arity_correct (logic_symbol_arity A) b \<Longrightarrow> logic_rational b \<Longrightarrow>
    \<not> prolog_unifiable A a b \<Longrightarrow>
    prolog_unification_failure A (LogicGoals (LogicUnify a b#gs)#es) es"

inductive prolog_failed_head where
  backtrack: "c < length P \<Longrightarrow> fst (P!c) = LAtom h us \<Longrightarrow>
    logic_tree_arity_correct (logic_symbol_arity A) (LFun (LogicUser f) ts) \<Longrightarrow>
    logic_rational (LFun (LogicUser f) ts) \<Longrightarrow>
    logic_tree_arity_correct (logic_symbol_arity A) (logic_embed (SFun (LogicUser h) us)) \<Longrightarrow>
    \<not> prolog_common_instance A (LFun (LogicUser f) ts) (logic_embed (SFun (LogicUser h) us)) \<Longrightarrow>
    prolog_failed_head A P (LogicClause (LogicAtom (LAtom f ts)#gs) c m#es) es"

fun prolog_match_terms where
  "prolog_match_terms atom term (LogicAtom a) = [atom a]"
| "prolog_match_terms atom term (LogicMeta t) = [term t]"
| "prolog_match_terms atom term (LogicUnify t u) = [term t,term u]"
| "prolog_match_terms atom term _ = []"

abbreviation prolog_call_tree where
  "prolog_call_tree a \<equiv> LFun (LogicUser (logic_predicate a)) (logic_arguments a)"
abbreviation prolog_head_tree where
  "prolog_head_tree a \<equiv> logic_embed (SFun (LogicUser (logic_predicate a)) (logic_arguments a))"

definition prolog_scoped_match where
  "prolog_scoped_match D a b C H s r \<longleftrightarrow>
    logic_substitution_in D s \<and> logic_substitution_in D r \<and> logic_subst s a = logic_subst r b \<and>
    (\<forall>u v. logic_substitution_in D u \<longrightarrow> logic_substitution_in D v \<longrightarrow>
      logic_subst u a = logic_subst v b \<longrightarrow> (\<exists>k.
      (\<forall>t\<in>insert a C. logic_subst k (logic_subst s t) = logic_subst u t) \<and>
      (\<forall>t\<in>insert b H. logic_subst k (logic_subst r t) = logic_subst v t)))"

abbreviation prolog_pending_terms where
  "prolog_pending_terms gs \<equiv> set (concat (map (prolog_match_terms prolog_call_tree id) gs))"
abbreviation prolog_body_terms where
  "prolog_body_terms bs \<equiv> set (concat (map (prolog_match_terms prolog_head_tree logic_embed) bs))"
abbreviation prolog_match_domain where
  "prolog_match_domain A t \<equiv> logic_rational t \<and> logic_tree_arity_correct (logic_symbol_arity A) t"

inductive prolog_unification_success where
  unify: "(\<forall>t\<in>insert a (insert b (prolog_pending_terms gs)). prolog_match_domain A t) \<Longrightarrow>
    logic_mgu (prolog_match_domain A) (LAtom () [a]) (LAtom () [b]) s \<Longrightarrow>
    prolog_unification_success A (LogicGoals (LogicUnify a b#gs)#es)
      (LogicGoals (map (logic_goal_map (logic_subst s)) gs)#es)"

inductive prolog_successful_head where
  resolve: "c < length P \<Longrightarrow> P!c = (h,bs) \<Longrightarrow>
    (\<forall>t\<in>insert (prolog_call_tree a) (prolog_pending_terms gs) \<union>
      insert (prolog_head_tree h) (prolog_body_terms bs). prolog_match_domain A t) \<Longrightarrow>
    prolog_scoped_match (prolog_match_domain A) (prolog_call_tree a) (prolog_head_tree h)
      (prolog_pending_terms gs) (prolog_body_terms bs) s r \<Longrightarrow>
    prolog_successful_head A P (LogicClause (LogicAtom a#gs) c m#es)
      (LogicGoals (map (logic_bind_cut m (logic_eval r)) bs @ map (logic_goal_map (logic_subst s)) gs)#es)"

end
