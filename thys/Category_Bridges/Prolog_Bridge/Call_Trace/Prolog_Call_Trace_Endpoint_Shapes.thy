theory Prolog_Call_Trace_Endpoint_Shapes
  imports Prolog_Call_Trace_Saved_Path
begin

lemma call_template_substitution:
  "map_term id f t = t\<cdot>(Var \<circ> f)"
  by (induct t) (auto simp: o_def intro!: map_cong)

lemma call_template_checked:
  assumes "prolog_checked_goal g"
  shows "prolog_checked_goal (lp_cut_map (lpc_seg_position_template vs) g)"
  unfolding lpc_seg_position_template_def[abs_def] call_template_substitution
  by (rule call_substituted_goal_checked[OF assms]) (simp add: prolog_checked_term_def)

lemma call_scope_goal_checked:
  "prolog_checked_goal g \<Longrightarrow> prolog_checked_goal (lp_cut_scope_goal r g)"
  by (cases g) simp_all

lemma call_scope_entry_checked:
  "prolog_checked_entry e \<Longrightarrow> prolog_checked_entry (lp_cut_scope_entry r e)"
  by (cases e) (auto simp: list_all_iff intro: call_scope_goal_checked)

lemma call_recover_saved:
  fixes ds :: "_ list"
  assumes sub: "set ds \<subseteq> set (prolog_ranked_stack es)" and checked: "list_all prolog_checked_entry es"
  shows "\<exists>ks. ds = prolog_ranked_stack ks \<and> list_all prolog_checked_entry ks"
proof -
  have "set ds \<subseteq> prolog_ranked_entry ` set es" using sub by (simp add: lp_cut_state_map_def map_map o_def)
  then show ?thesis
  proof (induct ds)
    case Nil show ?case by (intro exI[of _ "[]"]) (simp add: lp_cut_state_map_def)
  next
    case (Cons d ds)
    obtain e where e: "e \<in> set es" "d = prolog_ranked_entry e" using Cons.prems by auto
    obtain ks where ks: "ds = prolog_ranked_stack ks" "list_all prolog_checked_entry ks" using Cons.hyps Cons.prems by auto
    show ?case by (intro exI[of _ "e#ks"]) (use checked e ks in \<open>auto simp: lp_cut_state_map_def list_all_iff\<close>)
  qed
qed

end
