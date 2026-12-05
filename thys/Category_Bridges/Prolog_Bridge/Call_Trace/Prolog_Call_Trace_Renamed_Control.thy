theory Prolog_Call_Trace_Renamed_Control
  imports Prolog_Call_Trace_Renamed_Resolution
begin

lemma call_ordinary_runtime_step:
  fixes P :: "(string,string) lp_cut_program"
  assumes edge: "(lp_cut_state_eval s LPIVar,lp_cut_state_eval t LPIVar) \<in> rational_cut.mgu_source P"
    and shape: "cut_program_shape P"
    and problem: "logic_cut_problem snd (cut_rank_program (cut_program_back P)) q modes"
    and entries: "list_all prolog_checked_entry s"
    and ordinary: "prolog_ordinary reserved (cut_rank_program (cut_program_back P)) (prolog_ranked_stack s)"
  shows "prolog_call_trace_step snd reserved sig library (cut_rank_program (cut_program_back P))
    (prolog_ranked_stack s) (prolog_ranked_stack t)"
proof -
  note read = prolog_checked_stack_read[OF entries]
  show ?thesis
    by (rule prolog_call_trace_step.base, rule prolog_ordinary_mgu_step[OF edge shape problem
      prolog_stack_image_shape[OF conjunct1[OF read]] conjunct2[OF read] ordinary])
qed

lemma call_attach_finite_prune:
  "lpc_no_attach_finite rest (lpc_answer_prune m ss) = lp_cut_prune m (lpc_no_attach_finite rest ss)"
  by (induct ss) (auto simp: lpc_no_attach_finite_def split: prod.splits lp_cut_entry.splits)

lemma call_attach_finite_admin:
  "lpc_return_admin ss=Some (None,tt) \<Longrightarrow>
   lp_cut_check_admin (lpc_no_attach_finite rest ss) (lpc_no_attach_finite rest tt)"
  by (induct ss arbitrary: tt rule: lpc_return_admin.induct)
    (auto simp: lp_cut_check_admin_def lpc_no_attach_finite_def
      call_attach_finite_prune[unfolded lpc_no_attach_finite_def])

lemma call_attach_finite_fresh:
  assumes fresh: "lp_cut_fresh m (map fst ss)" and separate: "m\<notin>lpc_rest_scopes rest"
  shows "lp_cut_fresh m (lpc_no_attach_finite rest ss)"
proof -
  have ev: "lp_cut_fresh m (map fst (lpc_return_eval LPIVar ss))"
    using fresh by (simp add: lpc_return_eval_erases)
  have "lp_cut_fresh m (lp_cut_state_eval (lpc_no_attach_finite rest ss) LPIVar)"
    unfolding lpc_no_attach_finite_eval by (rule lpc_attach_fresh_extension[OF ev separate])
  then show ?thesis by simp
qed

lemma call_attach_finite_allocation:
  assumes fresh: "lp_cut_fresh m (LPCGoals (LPCAtom (Fun (LPCUser f) ts)#gs)#map fst saved)"
    and separate: "m\<notin>lpc_rest_scopes rest"
  shows "lp_cut_check_case P m f ts
    (gs @ map (lp_cut_map (\<lambda>t. t\<cdot>lpc_no_return_finite_env payload)) rest)
    (lpc_no_attach_finite rest saved)
    (lpc_no_attach_finite rest
      (map (\<lambda>c. (LPCClause (LPCAtom (Fun (LPCUser f) ts)#gs) c m,payload))
        (lp_cut_slice P (LPCUser f) (length ts)) @ (LPCBarrier m,payload)#saved))"
  using call_attach_finite_fresh[OF _ separate, where
    ss="(LPCGoals (LPCAtom (Fun (LPCUser f) ts)#gs),payload)#saved"] fresh
  by (simp add: lp_cut_check_case_def lpc_no_attach_finite_def map_map o_def)

context cut_runtime_domain
begin

lemma call_renamed_backtrack:
 assumes index: "c<length P" and clash: "lp_cut_check_clash fuel k a (fst (P!c))"
 shows "(
   lp_cut_state_eval (lpc_no_attach_finite rest
     ((LPCClause (LPCAtom (a\<cdot>(Var \<circ> p))#map (lp_cut_map (\<lambda>t. t\<cdot>(Var \<circ> p))) gs) c m,payload)#saved)) LPIVar,
   lp_cut_state_eval (lpc_no_attach_finite rest saved) LPIVar) \<in> mgu_source P"
 using mgu_source.backtrack[OF index lp_cut_check_clash_sound[OF clash, where \<eta>="LPIVar \<circ> p"]]
 by (auto simp: lpc_no_attach_finite_def lp_cut_state_map_def lp_ieval_finite_subst o_def)

lemma call_renamed_unify_failure:
 assumes failure: "lp_cut_check_equality fuel a b LPCAlwaysFailure"
 shows "(
   lp_cut_state_eval (lpc_no_attach_finite rest
     ((LPCGoals (LPCUnify (a\<cdot>(Var \<circ> p)) (b\<cdot>(Var \<circ> p))#
       map (lp_cut_map (\<lambda>t. t\<cdot>(Var \<circ> p))) gs),payload)#saved)) LPIVar,
   lp_cut_state_eval (lpc_no_attach_finite rest saved) LPIVar) \<in> mgu_source P"
 using mgu_source.unify_fail[OF lp_cut_equality_failure[OF failure, where \<eta>="LPIVar \<circ> p"]]
 by (auto simp: lpc_no_attach_finite_def lp_cut_state_map_def lp_ieval_finite_subst o_def)

end
end
