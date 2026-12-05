theory Prolog_Stack_Execution
  imports Prolog_Assignment_Execution
begin

abbreviation prolog_embed_term where "prolog_embed_term t \<equiv> logic_embed (prolog_public_term t)"

inductive prolog_goal_image where
  atom: "prolog_goal_image (LPCAtom (Fun (LPCUser f) ts))
    (LogicAtom (LAtom (f,length ts) (map prolog_embed_term ts)))"
| cut: "prolog_goal_image (LPCCut m) (LogicCut m)"
| success: "prolog_goal_image LPCTrue LogicSuccess"
| failure: "prolog_goal_image LPCFail LogicFailure"
| meta: "prolog_goal_image (LPCMeta t) (LogicMeta (prolog_embed_term t))"
| unify: "prolog_goal_image (LPCUnify s t) (LogicUnify (prolog_embed_term s) (prolog_embed_term t))"

inductive prolog_entry_image where
  goals: "list_all2 prolog_goal_image gs hs \<Longrightarrow> prolog_entry_image (LPCGoals gs) (LogicGoals hs)"
| clause: "list_all2 prolog_goal_image gs hs \<Longrightarrow> prolog_entry_image (LPCClause gs c m) (LogicClause hs c m)"
| barrier: "prolog_entry_image (LPCBarrier m) (LogicBarrier m)"

abbreviation prolog_stack_image where "prolog_stack_image \<equiv> list_all2 prolog_entry_image"

inductive_cases prolog_goals_imageE: "prolog_entry_image (LPCGoals gs) e"
inductive_cases prolog_atom_imageE: "prolog_goal_image (LPCAtom (Fun (LPCUser f) ts)) g"

lemma prolog_selected_binary_image:
  assumes "prolog_stack_image (LPCGoals (LPCAtom (Fun (LPCUser f) [a,b])#gs)#es) s"
  obtains hs saved where "s = LogicGoals (LogicAtom (LAtom (f,2) [prolog_embed_term a,prolog_embed_term b])#hs)#saved"
    "list_all2 prolog_goal_image gs hs" "prolog_stack_image es saved"
  using assms by (auto simp: list_all2_Cons1 elim!: prolog_goals_imageE prolog_atom_imageE)

lemma prolog_comparison_stack_step:
  assumes step: "lpp_machine_no_step fuel P (LPCGoals (LPCAtom (Fun (LPCUser f) [a,b])#gs)#es)
    (LPPMCompare l r held) successor_stack"
    and image: "prolog_stack_image (LPCGoals (LPCAtom (Fun (LPCUser f) [a,b])#gs)#es) s"
  shows "\<exists>t. prolog_stack_image successor_stack t \<and> prolog_numeric_step prolog_ranked_signature s t"
proof -
  obtain hs saved where src: "s = LogicGoals (LogicAtom (LAtom (f,2) [prolog_embed_term a,prolog_embed_term b])#hs)#saved"
    and gs: "list_all2 prolog_goal_image gs hs" and es: "prolog_stack_image es saved"
    using prolog_selected_binary_image[OF image] by blast
  let ?t = "if held then LogicGoals hs#saved else saved"
  obtain x y where ax: "prolog_represents_expression a x" and by': "prolog_represents_expression b y"
    and edge: "prolog_numeric_step prolog_ranked_signature
      (LogicGoals (LogicAtom (LAtom (f,2)
        [logic_embed (prolog_expression_source prolog_ranked_signature x),
         logic_embed (prolog_expression_source prolog_ranked_signature y)])#hs)#saved) ?t"
    and tgt: "successor_stack = (if held then LPCGoals gs#es else es)"
    using prolog_checked_comparison_execution[OF step, where public_goals=hs and public_saved=saved] by blast
  have "prolog_stack_image successor_stack ?t" using gs es
    by (cases held; simp add: tgt prolog_entry_image.goals)
  moreover have "prolog_numeric_step prolog_ranked_signature s ?t"
    using edge by (simp only: src prolog_public_expression[OF ax] prolog_public_expression[OF by'])
  ultimately show ?thesis by blast
qed

lemma prolog_subst_tree_simps:
  "logic_subst mu (LVar x) = mu x"
  "logic_subst mu (LFun f ts) = LFun f (map (logic_subst mu) ts)"
  by (subst logic_subst.code; simp)+

lemma prolog_term_substitution:
  "prolog_embed_term (t \<cdot> mu) = logic_subst (\<lambda>x. prolog_embed_term (mu x)) (prolog_embed_term t)"
  by (induct t) (auto simp: prolog_subst_tree_simps map_map intro!: map_cong)

lemma prolog_goal_substitution:
  assumes "prolog_goal_image g h"
  shows "prolog_goal_image (lp_cut_map (\<lambda>t. t \<cdot> mu) g)
    (logic_goal_map (logic_subst (\<lambda>x. prolog_embed_term (mu x))) h)"
proof -
  have atom: "prolog_goal_image (LPCAtom (Fun (LPCUser f) (map (\<lambda>t. t \<cdot> mu) ts)))
    (LogicAtom (LAtom (f,length ts) (map (\<lambda>t. logic_subst (\<lambda>x. prolog_embed_term (mu x)) (prolog_embed_term t)) ts)))" for f ts
    using prolog_goal_image.atom[of f "map (\<lambda>t. t \<cdot> mu) ts"]
    by (simp add: map_map o_def prolog_term_substitution)
  from assms show ?thesis by cases
    (auto simp: map_map o_def prolog_term_substitution[symmetric] intro: prolog_goal_image.intros
      atom[simplified prolog_term_substitution[symmetric]])
qed

lemma prolog_goals_substitution:
  assumes "list_all2 prolog_goal_image gs hs"
  shows "list_all2 prolog_goal_image (map (lp_cut_map (\<lambda>t. t \<cdot> mu)) gs)
    (map (logic_goal_map (logic_subst (\<lambda>x. prolog_embed_term (mu x)))) hs)"
  using assms by (induct rule: list_all2_induct) (auto intro: prolog_goal_substitution)

lemma prolog_assignment_target_image:
  assumes gs: "list_all2 prolog_goal_image gs hs" and es: "prolog_stack_image es saved"
  shows "prolog_stack_image (case lpp_machine_unifier a v of None \<Rightarrow> es
    | Some mu \<Rightarrow> LPCGoals (map (lp_cut_map (\<lambda>t. t\<cdot>mu)) gs)#es)
    (prolog_assignment_target a v hs saved)"
proof (cases a)
  case (Var x)
  have update: "(\<lambda>y. prolog_embed_term ((Var(x:=lpp_machine_term v)) y)) =
    (\<lambda>y. if y=x then prolog_embed_term (lpp_machine_term v) else LVar y)"
    by (rule ext; simp add: fun_upd_def)
  note images = prolog_goals_substitution[OF gs, where mu="Var(x:=lpp_machine_term v)"]
  show ?thesis using prolog_entry_image.goals[OF images, unfolded update] es
    by (simp add: Var prolog_assignment_target_def update prolog_entry_image.goals)
next
  case (Fun f args)
  have id_goals: "map (lp_cut_map (\<lambda>t. t)) gs = gs"
    by (induct gs; simp; rename_tac g rest; case_tac g; simp)
  show ?thesis using gs es
    by (simp add: Fun prolog_assignment_target_def id_goals prolog_entry_image.goals split: if_splits)
qed

lemma prolog_assignment_stack_step:
  assumes step: "lpp_machine_no_step fuel P (LPCGoals (LPCAtom (Fun (LPCUser f) [a,b])#gs)#es)
    (LPPMIs expr) successor_stack"
    and image: "prolog_stack_image (LPCGoals (LPCAtom (Fun (LPCUser f) [a,b])#gs)#es) s"
  shows "\<exists>t. prolog_stack_image successor_stack t \<and> prolog_numeric_step prolog_ranked_signature s t"
  using prolog_selected_binary_image[OF image] prolog_checked_assignment_execution[OF step]
    prolog_assignment_target_image by metis

end
