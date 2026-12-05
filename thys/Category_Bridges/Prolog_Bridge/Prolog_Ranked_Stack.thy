theory Prolog_Ranked_Stack
  imports Prolog_Ordinary_Execution Prolog_Stack_Execution
begin

lemma prolog_symbol_image:
  "cut_rank_symbol (cut_symbol_back f) n = prolog_ranked_symbol f n"
  by (cases f; simp)

lemma prolog_ranked_term_image:
  "cut_rank_tree (cut_tree_back (lp_ieval t LPIVar)) = prolog_embed_term t"
  by (induct t) (auto simp: prolog_symbol_image map_map o_def intro!: map_cong)

abbreviation prolog_ranked_goal where
  "prolog_ranked_goal g \<equiv> cut_rank_runtime_goal (cut_igoal_back (lp_cut_map (\<lambda>t. lp_ieval t LPIVar) g))"
abbreviation prolog_ranked_entry where
  "prolog_ranked_entry e \<equiv> cut_rank_choice (cut_ichoice_back (lp_cut_entry_map (\<lambda>t. lp_ieval t LPIVar) e))"

lemma prolog_goal_image_ranked:
  "prolog_goal_image g h \<Longrightarrow> prolog_ranked_goal g = h"
  by (erule prolog_goal_image.cases; simp add: cut_rank_runtime_atom_def map_map o_def prolog_ranked_term_image)

lemma prolog_goals_image_ranked:
  "list_all2 prolog_goal_image gs hs \<Longrightarrow> map prolog_ranked_goal gs = hs"
  by (induct rule: list_all2_induct) (auto dest: prolog_goal_image_ranked)

lemma prolog_entry_image_ranked:
  "prolog_entry_image e h \<Longrightarrow> prolog_ranked_entry e = h"
  by (erule prolog_entry_image.cases; simp add: map_map o_def prolog_goals_image_ranked)

lemma prolog_stack_image_ranked:
  "prolog_stack_image es hs \<Longrightarrow> prolog_ranked_stack es = hs"
  by (induct rule: list_all2_induct) (auto simp: lp_cut_state_map_def dest: prolog_entry_image_ranked)

lemma prolog_goal_image_shape:
  "prolog_goal_image g h \<Longrightarrow> cut_goal_shape cut_iatom_shape (lp_cut_map (\<lambda>t. lp_ieval t LPIVar) g)"
  by (erule prolog_goal_image.cases; simp)

lemma prolog_stack_image_shape:
  assumes "prolog_stack_image s hs"
  shows "list_all (cut_choice_shape cut_iatom_shape) (lp_cut_state_eval s LPIVar)"
proof -
  have goals: "list_all (cut_goal_shape cut_iatom_shape) (map (lp_cut_map (\<lambda>t. lp_ieval t LPIVar)) gs)"
    if "list_all2 prolog_goal_image gs ys" for gs ys
    using that by (induct rule: list_all2_induct) (auto dest: prolog_goal_image_shape)
  have entry: "cut_choice_shape cut_iatom_shape (lp_cut_entry_map (\<lambda>t. lp_ieval t LPIVar) e)"
    if "prolog_entry_image e h" for e h
    using that by cases (auto intro: goals)
  from assms show ?thesis by (induct rule: list_all2_induct) (auto simp: lp_cut_state_map_def intro: entry)
qed

lemma prolog_ordinary_stack_step:
  fixes P :: "(string,string) lp_cut_program"
  assumes checked: "lpc_no_step fuel P s action t"
    and shape: "cut_program_shape P"
    and program: "logic_cut_problem snd (cut_rank_program (cut_program_back P)) q modes"
    and src: "prolog_stack_image s hs" and tgt: "prolog_stack_image t ht"
    and correct: "logic_runtime_state_correct snd hs"
    and ordinary: "prolog_ordinary reserved (cut_rank_program (cut_program_back P)) hs"
  shows "prolog_execution_step snd reserved sig (cut_rank_program (cut_program_back P)) hs ht"
  using prolog_checked_ordinary[OF checked shape program prolog_stack_image_shape[OF src]]
    correct ordinary by (simp only: prolog_stack_image_ranked[OF src] prolog_stack_image_ranked[OF tgt]; blast)

end
