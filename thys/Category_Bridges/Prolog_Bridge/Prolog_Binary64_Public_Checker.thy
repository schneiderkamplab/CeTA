theory Prolog_Binary64_Public_Checker
  imports Prolog_Trace_Eligibility
begin

definition prolog_public_claim where
  "prolog_public_claim xml = (case parse_xml_string lpp_machine_no_certificate_parser xml of
    Bottom \<Rightarrow> None | Left err \<Rightarrow> None
  | Right (profile,P,q,modes,fuel,argv,core,before,after,initial_steps,steps) \<Rightarrow>
      (let gs = prolog_loop_goals core in
       if check_lpp_machine_no_xml xml \<and> cut_ranked_no_input P argv \<and>
         list_all prolog_checked_goal gs \<and> list_all (\<lambda>g. lp_cut_goal_scopes g={}) gs \<and>
         prolog_check_rows P [LPCGoals [LPCAtom (Fun (LPCUser q) argv)]] initial_steps \<and>
         prolog_check_rows P [LPCGoals gs] steps
       then Some (cut_rank_program (cut_program_back P),q,modes) else None))"

lemma prolog_unmarked_goal:
  assumes "prolog_goal_image g h" "lp_cut_goal_scopes g = {}"
  shows "logic_scope_goal r h = h"
  using assms by (cases rule: prolog_goal_image.cases) auto

lemma prolog_unmarked_goals:
  assumes "list_all2 prolog_goal_image gs hs" "list_all (\<lambda>g. lp_cut_goal_scopes g={}) gs"
  shows "map (logic_scope_goal r) hs = hs"
  using assms by (induct rule: list_all2_induct) (auto dest: prolog_unmarked_goal)

theorem prolog_public_claim_sound:
  assumes claim: "prolog_public_claim xml = Some (Q,q,modes)"
  shows "\<not> prolog_execution_terminates snd (\<lambda>p. p \<in> lpp_builtin_signature)
    prolog_ranked_signature Q (q,length modes) modes"
proof -
  obtain profile P fuel argv core before after initial_steps steps where
    parsed: "parse_xml_string lpp_machine_no_certificate_parser xml =
      Right (profile,P,q,modes,fuel,argv,core,before,after,initial_steps,steps)"
    and Q: "Q=cut_rank_program (cut_program_back P)"
    and ok: "check_lpp_machine_no_xml xml" and input: "cut_ranked_no_input P argv"
    and gs: "list_all prolog_checked_goal (prolog_loop_goals core)"
    and marks: "list_all (\<lambda>g. lp_cut_goal_scopes g={}) (prolog_loop_goals core)"
    and initial: "prolog_check_rows P [LPCGoals [LPCAtom (Fun (LPCUser q) argv)]] initial_steps"
    and loop: "prolog_check_rows P [LPCGoals (prolog_loop_goals core)] steps"
    using claim by (auto simp: prolog_public_claim_def Let_def split: sum_bot.splits prod.splits if_splits)
  have shape: "cut_program_shape P" and program: "logic_cut_problem snd Q (q,length modes) modes"
    and args: "list_all prolog_checked_term argv"
    using input by (simp_all add: Q cut_rank_problem cut_ranked_no_input_def prolog_checked_term_def
      cut_control_term_def prolog_checked_term_rank list_all_iff)
  have query: "logic_query (logic_symbol_arity snd) (LogicUser (q,length modes)) modes
      (LAtom (LogicUser (q,length modes)) (map prolog_public_term argv))"
    by (rule prolog_checked_query[OF _ _ args])
       (use check_lpp_machine_no_xml_sound[OF parsed ok] in auto)
  obtain hs where read: "list_all2 prolog_goal_image (prolog_loop_goals core) hs"
    using prolog_checked_goals_read[OF gs] by blast
  have image: "prolog_stack_image [LPCGoals (prolog_loop_goals core)] [LogicGoals hs]"
    using read by (simp add: prolog_entry_image.goals)
  have fixed: "map (logic_scope_choice r) [LogicGoals hs] = [LogicGoals hs]" for r
    by (simp add: prolog_unmarked_goals[OF read marks])
  show ?thesis unfolding Q
    by (rule prolog_binary64_xml_nontermination[OF parsed ok shape program[unfolded Q] query image])
       (use fixed initial loop args gs in \<open>auto intro: prolog_check_rows_sound\<close>)
qed

ML \<open>
val _ = if Thm_Deps.has_skip_proof [@{thm prolog_public_claim_sound}]
  orelse not (null (Thm_Deps.all_oracles [@{thm prolog_public_claim_sound}]))
  then error "Untrusted public Binary64 checker theorem" else ();
\<close>

end
