theory Prolog_Ordinary_Execution
  imports "Category_LP_Cut_NO_Bridge.LP_Cut_Ranked_NO_Checker"
    "Category_Specifications.Prolog_Execution_Spec"
begin

abbreviation prolog_ranked_stack where
  "prolog_ranked_stack s \<equiv> map cut_rank_choice (cut_state_back (lp_cut_state_eval s LPIVar))"

lemma prolog_symbolic_stack_finite:
  "list_all cut_choice_finite (lp_cut_state_eval s LPIVar)"
proof -
  let ?eval = "\<lambda>t. lp_ieval t LPIVar"
  have goal: "cut_goal_finite (lp_cut_map ?eval g)" for g
    by (cases g; simp_all)
  have entry: "cut_choice_finite (lp_cut_entry_map ?eval e)" for e
    by (cases e; simp_all add: list_all_iff goal[unfolded list_all_iff])
  show ?thesis by (simp add: lp_cut_state_map_def list_all_iff entry)
qed

lemma prolog_ordinary_mgu_step:
  fixes P :: "(string,string) lp_cut_program"
  assumes checked: "(lp_cut_state_eval s LPIVar, lp_cut_state_eval t LPIVar) \<in> rational_cut.mgu_source P"
    and shape: "cut_program_shape P"
    and program: "logic_cut_problem snd (cut_rank_program (cut_program_back P)) q modes"
    and state: "list_all (cut_choice_shape cut_iatom_shape) (lp_cut_state_eval s LPIVar)"
    and correct: "logic_runtime_state_correct snd (prolog_ranked_stack s)"
    and ordinary: "prolog_ordinary reserved (cut_rank_program (cut_program_back P)) (prolog_ranked_stack s)"
  shows "prolog_execution_step snd reserved sig (cut_rank_program (cut_program_back P))
    (prolog_ranked_stack s) (prolog_ranked_stack t)"
proof -
  have projection: "cut_rational_runtime (cut_tree (cut_unrank_tree u)) \<Longrightarrow>
      cut_rank_tree (cut_unrank_tree u) = u \<Longrightarrow>
      cut_rational_runtime (cut_tree (cut_unrank_tree
        (logic_arity_project (logic_symbol_arity snd) undefined u)))" for u
    by (simp add: cut_rational_runtime_def cut_rational_projection_closed)
  have domains: "(\<lambda>u. cut_rational_runtime (cut_tree (cut_unrank_tree u)) \<and>
      logic_tree_arity_correct (logic_symbol_arity snd) u) =
    (\<lambda>u. logic_rational u \<and> logic_tree_arity_correct (logic_symbol_arity snd) u)"
    by (rule ext) (auto simp: cut_rational_runtime_def cut_typed_unrank_rational)
  note edge = rational_cut.ranked_no_step[OF checked shape program state prolog_symbolic_stack_finite correct projection]
  show ?thesis by (rule prolog_execution_step.ordinary[OF ordinary])
    (use edge in \<open>simp only: logic_cut_step_domain_cong[OF domains]\<close>)
qed

lemma prolog_checked_ordinary:
  fixes P :: "(string,string) lp_cut_program"
  assumes checked: "lpc_no_step fuel P s action t"
    and shape: "cut_program_shape P"
    and program: "logic_cut_problem snd (cut_rank_program (cut_program_back P)) q modes"
    and state: "list_all (cut_choice_shape cut_iatom_shape) (lp_cut_state_eval s LPIVar)"
    and correct: "logic_runtime_state_correct snd (prolog_ranked_stack s)"
    and ordinary: "prolog_ordinary reserved (cut_rank_program (cut_program_back P)) (prolog_ranked_stack s)"
  shows "prolog_execution_step snd reserved sig (cut_rank_program (cut_program_back P))
    (prolog_ranked_stack s) (prolog_ranked_stack t)"
  by (rule prolog_ordinary_mgu_step[OF rational_cut.no_step_sound[OF checked] shape program state correct ordinary])

end
