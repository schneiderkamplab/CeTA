theory Prolog_Call_Trace_Saved_Path
  imports Prolog_Call_Trace_Return_Path
begin

lemma call_attached_marks:
  assumes checked: "list_all prolog_checked_entry (call_attached_state rest p extra ss)"
  shows "prolog_stack_marks (call_public_state rest p extra ss) =
    (\<Union>e\<in>set (lpc_attach rest (lpc_return_eval LPIVar (lpc_no_rename_rows p extra ss))). lp_cut_entry_scopes e)"
  unfolding lpc_no_attach_finite_eval[symmetric]
  using call_checked_stack_marks[OF checked] by (simp add: lp_cut_state_map_def)

lemma call_public_new_marks:
  assumes boundary: "lpp_no_return_owned_boundary ss tt"
    and src: "list_all prolog_checked_entry (call_attached_state rest p extra ss)"
    and tgt: "list_all prolog_checked_entry (call_attached_state rest p extra tt)"
  shows "prolog_stack_marks (call_public_state rest p extra tt) -
    prolog_stack_marks (call_public_state rest p extra ss) \<subseteq> lpc_no_rows_scopes tt"
proof -
  have frames: "lpc_no_rows_have_frame (lpc_return_eval LPIVar (lpc_no_rename_rows p extra tt)) \<Longrightarrow>
      lpc_no_rows_have_frame (lpc_return_eval LPIVar (lpc_no_rename_rows p extra ss))"
    using boundary by (simp add: lpp_no_return_owned_boundary_def lpc_no_rows_frames_renamed_eval)
  show ?thesis using lpc_no_attachment_delta_bound[where tt="lpc_return_eval LPIVar (lpc_no_rename_rows p extra tt)" and
    ss="lpc_return_eval LPIVar (lpc_no_rename_rows p extra ss)" and rest=rest, OF frames]
    by (simp only: call_attached_marks[OF src] call_attached_marks[OF tgt] lpc_no_rows_scopes_renamed_eval)
qed

lemma call_public_scoped_path:
  assumes path: "prolog_public_trace (call_public_step P) s us t" and inj: "inj r"
  shows "prolog_public_trace (call_public_step P) (map (logic_scope_choice r) s)
    (map (map (logic_scope_choice r)) us) (map (logic_scope_choice r) t)"
  using path by (induct us arbitrary: s) (auto intro: prolog_call_trace_scopes[OF _ inj])

lemma call_public_scoped_marks:
  "prolog_stack_marks (map (logic_scope_choice r) es) = r ` prolog_stack_marks es"
  by (auto simp: prolog_stack_marks_def logic_scope_choice_marks)

lemma call_separate_image_difference:
  assumes "Y - X \<subseteq> S" and "r ` S \<inter> B = {}"
  shows "(r ` Y - r ` X) \<inter> B = {}"
  using assms by blast

lemma call_public_saved_bounds:
  fixes p :: "string \<Rightarrow> string"
  assumes boundary: "lpp_no_return_boundaries ss steps" and initial: "call_checked_rows ss"
    and states: "\<forall>act uu. (act,uu)\<in>set steps \<longrightarrow> call_checked_rows uu"
    and support: "\<forall>uu\<in>set (map snd steps). lpc_no_rows_scopes uu \<subseteq> S"
    and disjoint: "r ` S \<inter> prolog_stack_marks saved = {}"
    and rest: "list_all prolog_checked_goal rest" and extra: "list_all prolog_checked_term extra"
  defines "F \<equiv> \<lambda>uu. map (logic_scope_choice r) (call_public_state rest p extra uu)"
  shows "\<forall>(v,w)\<in>set (zip (F ss # map (F \<circ> snd) steps) (map (F \<circ> snd) steps)).
    (prolog_stack_marks w - prolog_stack_marks v) \<inter> prolog_stack_marks saved = {}"
  using boundary initial states support
proof (induct steps arbitrary: ss)
  case Nil then show ?case by simp
next
  case (Cons row steps)
  obtain act uu where row: "row=(act,uu)" by (cases row) simp
  have local_bound: "lpp_no_return_owned_boundary ss uu" and tail: "lpp_no_return_boundaries uu steps"
    and target: "call_checked_rows uu" and scope: "lpc_no_rows_scopes uu \<subseteq> S"
    using Cons.prems row by auto
  have inc: "prolog_stack_marks (call_public_state rest p extra uu) -
    prolog_stack_marks (call_public_state rest p extra ss) \<subseteq> S"
    by (rule subset_trans[OF call_public_new_marks[OF local_bound
      call_attached_state_checked[OF Cons.prems(2) extra rest] call_attached_state_checked[OF target extra rest]] scope])
  have local_sep: "(prolog_stack_marks (F uu) - prolog_stack_marks (F ss)) \<inter> prolog_stack_marks saved = {}"
    unfolding F_def call_public_scoped_marks by (rule call_separate_image_difference[OF inc disjoint])
  show ?case using Cons.hyps[OF tail target] local_sep Cons.prems row by auto
qed

lemma call_public_extend_path:
  fixes p :: "string \<Rightarrow> string"
  assumes path: "prolog_public_trace (call_public_step P) (call_public_state rest p extra ss)
      (map (\<lambda>row. call_public_state rest p extra (snd row)) steps) (call_public_state rest p extra tt)"
    and boundary: "lpp_no_return_boundaries ss steps" and initial: "call_checked_rows ss"
    and states: "\<forall>act uu. (act,uu)\<in>set steps \<longrightarrow> call_checked_rows uu"
    and disjoint: "r ` lpp_no_trace_scope_support steps \<inter> prolog_stack_marks saved = {}"
    and rest: "list_all prolog_checked_goal rest" and extra: "list_all prolog_checked_term extra"
    and inverse: "inj r" and nonempty: "steps\<noteq>[]"
  shows "\<exists>ds. tranclp (call_public_step P)
    (map (logic_scope_choice r) (call_public_state rest p extra ss) @ saved)
    (map (logic_scope_choice r) (call_public_state rest p extra tt) @ ds) \<and> set ds \<subseteq> set saved"
proof -
  let ?F = "\<lambda>uu. map (logic_scope_choice r) (call_public_state rest p extra uu)"
  have scoped: "prolog_public_trace (call_public_step P) (?F ss) (map (?F \<circ> snd) steps) (?F tt)"
    using call_public_scoped_path[OF path inverse] by (simp add: map_map o_def)
  show ?thesis by (rule prolog_call_trace_append_path[OF scoped call_public_saved_bounds[OF boundary initial states
    lpp_no_trace_scope_support_targets[of steps] disjoint rest extra]]) (simp add: nonempty)
qed

end
