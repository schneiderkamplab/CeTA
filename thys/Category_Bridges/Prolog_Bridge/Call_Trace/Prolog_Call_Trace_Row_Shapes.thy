theory Prolog_Call_Trace_Row_Shapes
  imports Prolog_Call_Trace_Attachment
begin

lemma call_substituted_term_checked:
  assumes ok: "prolog_checked_term t" and subst: "\<And>x. prolog_checked_term (f x)"
  shows "prolog_checked_term (t\<cdot>f)"
  using ok
proof (induct t)
  case (Var x) then show ?case by (simp add: subst)
next
  case (Fun h ts)
  have read: "prolog_checked_term (Fun h xs) =
    (logic_symbol_arity snd (prolog_ranked_symbol h (length xs)) = length xs \<and>
     (\<forall>x\<in>set xs. prolog_checked_term x))" for xs
    by (simp only: prolog_checked_term_def prolog_public_term.simps arity_correct.simps
      length_map list_all_iff set_map ball_simps; blast)
  show ?case using Fun by (simp add: read)
qed

lemma call_substituted_goal_checked:
  assumes ok: "prolog_checked_goal g" and subst: "\<And>x. prolog_checked_term (f x)"
  shows "prolog_checked_goal (lp_cut_map (\<lambda>t. t\<cdot>f) g)"
  using ok by (induct g rule: prolog_checked_goal.induct)
    (auto simp: list_all_iff intro: call_substituted_term_checked[OF _ subst])

lemma call_payload_env_checked:
  "list_all prolog_checked_term payload \<Longrightarrow> prolog_checked_term (lpc_no_return_finite_env payload n)"
  by (auto simp: lpc_no_return_finite_env_def list_all_iff prolog_checked_term_def
    to_signature_def)

lemma call_attached_entry_checked:
  assumes "prolog_checked_entry e" "list_all prolog_checked_goal rest" "list_all prolog_checked_term payload"
  shows "prolog_checked_entry (lpc_no_attach_finite_frame rest (e,payload))"
  using assms by (cases e) (auto simp: list_all_iff intro: call_substituted_goal_checked
    call_payload_env_checked[OF assms(3)])

lemma call_attached_rows_checked:
  assumes "list_all (\<lambda>(e,payload). prolog_checked_entry e \<and> list_all prolog_checked_term payload) ss"
    "list_all prolog_checked_goal rest"
  shows "list_all prolog_checked_entry (lpc_no_attach_finite rest ss)"
proof -
  have frame: "prolog_checked_entry (lpc_no_attach_finite_frame rest row)" if member: "row \<in> set ss" for row
  proof -
    obtain e ts where row: "row=(e,ts)" by (cases row)
    have ok: "prolog_checked_entry e \<and> list_all prolog_checked_term ts"
      using assms(1)[unfolded list_all_iff, THEN bspec, OF member] by (simp add: row list_all_iff)
    show ?thesis unfolding row by (rule call_attached_entry_checked[OF conjunct1[OF ok] assms(2) conjunct2[OF ok]])
  qed
  show ?thesis using frame by (simp add: lpc_no_attach_finite_def list_all_iff)
qed

definition call_checked_rows :: "string lpc_return_state \<Rightarrow> bool" where
  "call_checked_rows ss = list_all
    (\<lambda>(e,payload). prolog_checked_entry e \<and> list_all prolog_checked_term payload) ss"

lemma call_renamed_term_checked:
  "prolog_checked_term t \<Longrightarrow> prolog_checked_term (t\<cdot>(Var \<circ> p))"
  by (rule call_substituted_term_checked) (simp_all add: prolog_checked_term_def)

lemma call_renamed_entry_checked:
  "prolog_checked_entry e \<Longrightarrow> prolog_checked_entry (lp_cut_entry_map (\<lambda>t. t\<cdot>(Var \<circ> p)) e)"
  by (cases e) (auto simp: list_all_iff intro: call_substituted_goal_checked
    simp: prolog_checked_term_def)

lemma call_renamed_rows_checked:
  assumes "call_checked_rows ss" "list_all prolog_checked_term extra"
  shows "call_checked_rows (lpc_no_rename_rows p extra ss)"
  using assms by (auto simp: call_checked_rows_def lpc_no_rename_rows_def list_all_iff
    map_prod_def case_prod_unfold intro: call_renamed_term_checked call_renamed_entry_checked)

definition call_checked_edge_shapes :: "string list \<Rightarrow> (string lpc_term \<times> (lpp_machine_no_action \<times> string lpc_return_state) list) list \<Rightarrow> bool" where
  "call_checked_edge_shapes vs edges = list_all (\<lambda>(a,steps).
    call_checked_rows [(LPCGoals [LPCAtom a],map Var vs)] \<and>
    list_all (\<lambda>(act,ss). call_checked_rows ss) steps) edges"

lemma call_edge_row_shapes:
  "call_checked_edge_shapes vs edges \<Longrightarrow> (a,steps)\<in>set edges \<Longrightarrow>
   call_checked_rows [(LPCGoals [LPCAtom a],map Var vs)] \<and>
   (\<forall>act ss. (act,ss)\<in>set steps \<longrightarrow> call_checked_rows ss)"
  unfolding call_checked_edge_shapes_def list_all_iff
  by (drule bspec, assumption, simp only: case_prod_conv; blast)

end
