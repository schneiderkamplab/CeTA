theory Prolog_Public_Verdict
  imports Prolog_Checked_Trace
begin

fun prolog_loop_goals where
  "prolog_loop_goals (Inl atom) = [LPCAtom atom]"
| "prolog_loop_goals (Inr gs) = gs"

lemma prolog_ranked_append:
  "prolog_ranked_stack (s@t) = prolog_ranked_stack s @ prolog_ranked_stack t"
  by (simp add: lp_cut_state_map_def)

theorem prolog_binary64_xml_nontermination:
  assumes parsed: "parse_xml_string lpp_machine_no_certificate_parser xml =
      Right (profile,P,q,modes,fuel,argv,core,before,after,initial_steps,steps)"
    and accepted: "check_lpp_machine_no_xml xml"
    and shape: "cut_program_shape P"
    and program: "logic_cut_problem snd (cut_rank_program (cut_program_back P)) (q,length modes) modes"
    and query: "logic_query (logic_symbol_arity snd) (LogicUser (q,length modes)) modes
      (LAtom (LogicUser (q,length modes)) (map prolog_public_term argv))"
    and core_image: "prolog_stack_image [LPCGoals (prolog_loop_goals core)] hs"
    and fixed: "\<And>r. inj r \<Longrightarrow> map (logic_scope_choice r) hs = hs"
    and prefix_rows: "prolog_trace_rows P [LPCGoals [LPCAtom (Fun (LPCUser q) argv)]] initial_steps"
    and loop_rows: "prolog_trace_rows P [LPCGoals (prolog_loop_goals core)] steps"
  shows "\<not> prolog_execution_terminates snd (\<lambda>p. p \<in> lpp_builtin_signature)
    prolog_ranked_signature (cut_rank_program (cut_program_back P)) (q,length modes) modes"
proof -
  let ?s = "[LPCGoals [LPCAtom (Fun (LPCUser q) argv)]]"
  let ?c = "[LPCGoals (prolog_loop_goals core)]"
  let ?start = "[LogicGoals [LogicAtom (LAtom (q,length modes) (map prolog_embed_term argv))]]"
  let ?check = "lpp_machine_no_step fuel P"
  let ?R = "prolog_execution_step snd (\<lambda>p. p \<in> lpp_builtin_signature)
      prolog_ranked_signature (cut_rank_program (cut_program_back P))"
  let ?trace = "\<lambda>rows. map (\<lambda>row. prolog_ranked_stack (snd row)) rows"
  have facts: "length argv=length modes" "steps \<noteq> []"
    "lpp_checked_builtin_trace ?check ?s initial_steps (?c@before)"
    "lpp_checked_builtin_trace ?check ?c steps (?c@after)"
    using parsed accepted by (cases core; auto simp: check_lpp_machine_no_xml_def
      lpp_machine_no_check_source_code lpp_machine_no_check_goals_source_code)+
  have selected: "prolog_goal_image (LPCAtom (Fun (LPCUser q) argv))
    (LogicAtom (LAtom (q,length modes) (map prolog_embed_term argv)))"
    using prolog_goal_image.atom[of q argv] facts(1) by simp
  have src: "prolog_stack_image ?s ?start" by (simp add: selected prolog_entry_image.goals)
  have read: "prolog_ranked_stack ?c = hs" by (rule prolog_stack_image_ranked[OF core_image])
  have init: "prolog_public_trace ?R ?start (?trace initial_steps) (hs@prolog_ranked_stack before)"
    using prolog_checked_public_trace[OF facts(3) prefix_rows src program shape]
    by (simp only: prolog_ranked_append read)
  obtain a rest where steps: "steps=a#rest" using facts(2) by (cases steps; auto)
  have loop: "prolog_public_trace ?R hs (prolog_ranked_stack (snd a)#?trace rest) (hs@prolog_ranked_stack after)"
    using prolog_checked_public_trace[OF facts(4) loop_rows core_image program shape]
    by (simp only: steps list.map prolog_ranked_append read)
  show ?thesis by (rule prolog_public_trace_nontermination[OF query _ loop fixed])
    (use init in \<open>simp only: map_map o_def\<close>)
qed

ML \<open>
val _ = if Thm_Deps.has_skip_proof [@{thm prolog_binary64_xml_nontermination}]
  orelse not (null (Thm_Deps.all_oracles [@{thm prolog_binary64_xml_nontermination}]))
  then error "Untrusted public Binary64 nontermination theorem" else ();
\<close>

end
