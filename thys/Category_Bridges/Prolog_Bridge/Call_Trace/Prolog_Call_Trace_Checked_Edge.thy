theory Prolog_Call_Trace_Checked_Edge
  imports Prolog_Call_Trace_Endpoint_Shapes
begin

lemma call_trace_final_checked:
  "lpp_no_return_trace fuel P reserved ss steps tt \<Longrightarrow> call_checked_rows ss \<Longrightarrow>
   (\<forall>act uu. (act,uu)\<in>set steps \<longrightarrow> call_checked_rows uu) \<Longrightarrow> call_checked_rows tt"
  by (induct steps arbitrary: ss) (auto split: prod.splits)

lemma call_checked_edge_repeat:
 fixes a b :: "(string lp_cut_symbol,string) term"
 assumes checked: "lpp_no_return_trace fuel P reserved
    [(LPCGoals [LPCAtom a],map Var vs)] steps
    ((LPCGoals (LPCAtom b#pending),payload)#saved)"
   and boundaries: "lpp_no_return_boundaries [(LPCGoals [LPCAtom a],map Var vs)] steps"
   and nonempty: "steps\<noteq>[]"
   and distinct: "distinct vs"
   and cover: "vars_term a \<subseteq> set vs" "vars_term b \<subseteq> set vs"
   and shape: "cut_program_shape P"
   and problem: "logic_cut_problem snd (cut_rank_program (cut_program_back P)) q modes"
   and admitted: "\<forall>act\<in>set (map fst steps). call_public_action act"
   and initial_rows: "call_checked_rows [(LPCGoals [LPCAtom a],map Var vs)]"
   and states: "\<forall>act uu. (act,uu)\<in>set steps \<longrightarrow> call_checked_rows uu"
   and caller: "list_all prolog_checked_goal gs" "list_all prolog_checked_entry es"
 shows "\<exists>hs fs. list_all prolog_checked_goal hs \<and> list_all prolog_checked_entry fs \<and>
   tranclp (call_public_step P) (prolog_recurrent_call_stack a gs es) (prolog_recurrent_call_stack b hs fs)"
proof -
 let ?start = "[(LPCGoals [LPCAtom a],map Var vs)]"
 let ?finish = "((LPCGoals (LPCAtom b#pending),payload)#saved)"
 obtain extra where extra_distinct: "distinct (vs@extra)"
   and extra_separate: "set extra \<inter> set vs = {}"
   and extra_cover: "\<forall>g\<in>set gs. \<forall>t\<in>set (lp_cut_terms g). vars_term t \<subseteq> set (vs@extra)"
   and observation: "map (lp_cut_map (\<lambda>t. lp_ieval (lpc_seg_position_template (vs@extra) t)
     (lpc_return_env (map Var vs @ map Var extra) LPIVar))) gs =
     map (lp_cut_map (\<lambda>t. lp_ieval t LPIVar)) gs"
   using lpc_return_context_template[OF distinct, of gs] by (elim exE conjE) assumption
 let ?rest = "map (lp_cut_map (lpc_seg_position_template (vs@extra))) gs"
 have observed: "map (lp_cut_map (\<lambda>t. lp_ieval t
   (lpc_return_env (map Var vs @ map Var extra) LPIVar))) ?rest =
   map (lp_cut_map (\<lambda>t. lp_ieval t LPIVar)) gs"
   using observation by (simp add: map_map o_def lp_cut_map_comp)
 let ?V = "lpp_no_return_trace_support P ?start steps"
 have separate: "set vs \<inter> set extra = {}" using extra_separate by auto
 obtain p where inverse_p: "\<forall>x. p (p x) = x"
   and fixed_p: "\<forall>x\<in>set vs. p x = x"
   and disjoint_p: "set extra \<inter> p ` ?V = {}"
   using lpc_no_fresh_finite_support[where A="set vs" and S="?V" and C="set extra",
     OF finite_set lpp_no_return_trace_support_finite finite_set separate]
   by (elim exE conjE) assumption
 have safe: "(\<Union>t\<in>set (map Var extra). vars_term t) \<inter> p ` ?V = {}"
   using disjoint_p by simp
 let ?S = "lpp_no_trace_scope_support steps"
 let ?E = "(\<Union>e\<in>set (LPCGoals gs#es). lp_cut_entry_scopes e)"
 obtain r where inverse_r: "\<forall>x. r (r x) = x" and bij_r: "bij r"
   and disjoint_r: "r ` ?S \<inter> ?E = {}"
   using lpc_no_fresh_scope_permutation[where S="?S" and E="?E",
     OF lpp_no_trace_scope_support_finite lpc_no_scopes_finite]
   by (elim exE conjE) assumption
 have injective: "inj r" using bij_r by (simp add: bij_def)
 have rest_separate: "r ` ?S \<inter> lpc_rest_scopes ?rest = {}"
   using disjoint_r by auto
 have saved_scopes: "r ` ?S \<inter> (\<Union>e\<in>set es. lp_cut_entry_scopes e) = {}"
   using disjoint_r by (simp only: list.set image_insert Union_insert Int_Un_distrib Un_empty)
 have saved_separate: "r ` ?S \<inter> prolog_stack_marks (prolog_ranked_stack es) = {}"
   by (subst call_checked_stack_marks[OF caller(2)]) (rule saved_scopes)
 let ?pre = "map (lp_cut_scope_goal r) ?rest"
 have scopes: "\<forall>action\<in>set (map fst steps). lpp_no_action_scope_safe ?pre action"
   by (rule lpp_no_trace_scope_preimage_safe[OF inverse_r rest_separate])
 have rest_ok: "list_all prolog_checked_goal ?pre"
   using caller(1) by (auto simp: list_all_iff intro: call_scope_goal_checked call_template_checked)
 have extra_ok: "list_all prolog_checked_term (map Var extra)"
   by (simp add: list_all_iff prolog_checked_term_def)
 let ?F = "call_public_state ?pre p (map Var extra)"
 have trace: "prolog_public_trace (call_public_step P) (?F ?start)
     (map (\<lambda>row. ?F (snd row)) steps) (?F ?finish)"
   by (rule call_public_return_path[OF checked _ safe scopes admitted initial_rows states extra_ok rest_ok shape problem])
     (use inverse_p in auto)
 obtain ds where path: "tranclp (call_public_step P)
     (map (logic_scope_choice r) (?F ?start) @ prolog_ranked_stack es)
     (map (logic_scope_choice r) (?F ?finish) @ ds)" and sub: "set ds \<subseteq> set (prolog_ranked_stack es)"
   using call_public_extend_path[OF trace boundaries initial_rows states saved_separate rest_ok extra_ok injective nonempty] by blast
 obtain ks where ds: "ds = prolog_ranked_stack ks" and ks: "list_all prolog_checked_entry ks"
   using call_recover_saved[OF sub caller(2)] by blast
 have pre_observed: "map (lp_cut_map (\<lambda>t. lp_ieval t
   (lpc_return_env (map Var vs @ map Var extra) LPIVar))) ?pre =
   map (lp_cut_map (\<lambda>t. lp_ieval t LPIVar)) (map (lp_cut_scope_goal r) gs)"
   by (simp only: lpc_no_scope_goals_map observed)
 have restore_goal: "lp_cut_scope_goal r (lp_cut_scope_goal r g) = g" for g
   by (cases g) (simp_all add: inverse_r)
 have initial: "map (lp_cut_scope_entry r)
   (lpc_attach ?pre (lpc_return_eval LPIVar (lpc_no_rename_rows p (map Var extra) ?start))) @
    lp_cut_state_eval es LPIVar = lp_cut_state_eval (LPCGoals (LPCAtom a#gs)#es) LPIVar"
   by (simp only: lpc_no_return_initial_attachment[OF fixed_p cover(1) pre_observed]
      lpc_no_scope_state_eval)
      (simp add: lp_cut_state_map_def restore_goal)
 have public_initial: "map (logic_scope_choice r) (?F ?start) @ prolog_ranked_stack es =
      prolog_recurrent_call_stack a gs es"
   using arg_cong[OF initial, of "\<lambda>st. map cut_rank_choice (cut_state_back st)"]
   by (simp add: lpc_no_attach_finite_eval[symmetric] map_map o_def call_rank_scoped_choice)
 have fixed_b: "\<forall>x\<in>vars_term b. p x = x" using cover(2) fixed_p by auto
 have atom: "b\<cdot>(Var \<circ> p) = b" by (rule lpc_no_fixed_term_rename[OF fixed_b])
 let ?state = "map (lp_cut_scope_entry r) (call_attached_state ?pre p (map Var extra) ?finish) @ ks"
 obtain hs fs where final: "?state = LPCGoals (LPCAtom b#hs)#fs"
   by (simp add: lpc_no_attach_finite_def lpc_no_rename_rows_def atom; blast)
 have last: "call_checked_rows ?finish" using call_trace_final_checked[OF checked initial_rows states] .
 have valid: "list_all prolog_checked_entry ?state" using call_attached_state_checked[OF last extra_ok rest_ok] ks
   by (auto simp: list_all_iff intro: call_scope_entry_checked)
 have rank_append: "prolog_ranked_stack (xs @ ys) = prolog_ranked_stack xs @ prolog_ranked_stack ys" for xs ys
   by (simp add: lp_cut_state_map_def)
 have public_final: "map (logic_scope_choice r) (?F ?finish) @ ds = prolog_recurrent_call_stack b hs fs"
   unfolding ds using arg_cong[OF final, of "\<lambda>st. prolog_ranked_stack st"]
   by (simp only: rank_append call_rank_scoped_stack)
 have valid_final: "list_all prolog_checked_goal hs \<and> list_all prolog_checked_entry fs"
   using valid[unfolded final] by simp
 show ?thesis by (intro exI[of _ hs] exI[of _ fs] conjI)
   (rule conjunct1[OF valid_final], rule conjunct2[OF valid_final], rule path[unfolded public_initial public_final])
qed

end
