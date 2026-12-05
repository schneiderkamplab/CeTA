theory Prolog_Trace_Eligibility
  imports Prolog_Public_Verdict
begin

definition prolog_checked_term where
  "prolog_checked_term t = arity_correct (logic_symbol_arity snd) (prolog_public_term t)"

fun prolog_checked_goal where
  "prolog_checked_goal (LPCAtom (Fun (LPCUser f) ts)) = list_all prolog_checked_term ts"
| "prolog_checked_goal (LPCAtom _) = False"
| "prolog_checked_goal (LPCExpand a m) = False"
| "prolog_checked_goal g = list_all prolog_checked_term (lp_cut_terms g)"

fun prolog_checked_entry where
  "prolog_checked_entry (LPCGoals gs) = list_all prolog_checked_goal gs"
| "prolog_checked_entry (LPCClause gs c m) = list_all prolog_checked_goal gs"
| "prolog_checked_entry (LPCBarrier m) = True"

lemma prolog_checked_goal_read:
  "prolog_checked_goal g \<Longrightarrow> \<exists>h. prolog_goal_image g h \<and> logic_runtime_goal_correct snd h"
  by (induct g rule: prolog_checked_goal.induct)
    (auto simp: prolog_checked_term_def list_all_iff intro!: prolog_goal_image.intros exI conjI)

lemma prolog_image_list:
  assumes step: "\<And>x. G x \<Longrightarrow> \<exists>h. R x h \<and> H h" and gs: "list_all G xs"
  shows "\<exists>hs. list_all2 R xs hs \<and> list_all H hs"
  using gs
proof (induct xs)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  obtain h where h: "R x h" "H h" using step Cons.prems by auto
  obtain hs where hs: "list_all2 R xs hs" "list_all H hs" using Cons by auto
  show ?case by (rule exI[of _ "h#hs"]) (simp add: h hs)
qed

lemma prolog_checked_goals_read:
  "list_all prolog_checked_goal gs \<Longrightarrow>
    \<exists>hs. list_all2 prolog_goal_image gs hs \<and> list_all (logic_runtime_goal_correct snd) hs"
  by (rule prolog_image_list[OF prolog_checked_goal_read])

lemma prolog_checked_entry_read:
  assumes entry_ok: "prolog_checked_entry e"
  shows "\<exists>h. prolog_entry_image e h \<and> logic_runtime_choice_correct snd h"
proof (cases e)
  case (LPCGoals gs)
  from entry_ok obtain hs where hs: "list_all2 prolog_goal_image gs hs" "list_all (logic_runtime_goal_correct snd) hs"
    unfolding LPCGoals by (auto dest!: prolog_checked_goals_read)
  show ?thesis by (rule exI[of _ "LogicGoals hs"]) (simp add: LPCGoals hs prolog_entry_image.goals)
next
  case (LPCClause gs c m)
  from entry_ok obtain hs where hs: "list_all2 prolog_goal_image gs hs" "list_all (logic_runtime_goal_correct snd) hs"
    unfolding LPCClause by (auto dest!: prolog_checked_goals_read)
  show ?thesis by (rule exI[of _ "LogicClause hs c m"]) (simp add: LPCClause hs prolog_entry_image.clause)
next
  case (LPCBarrier m)
  show ?thesis by (rule exI[of _ "LogicBarrier m"]) (simp add: LPCBarrier prolog_entry_image.barrier)
qed

lemma prolog_checked_stack_read:
  assumes "list_all prolog_checked_entry s"
  shows "prolog_stack_image s (prolog_ranked_stack s) \<and> logic_runtime_state_correct snd (prolog_ranked_stack s)"
proof -
  have "\<exists>hs. prolog_stack_image s hs \<and> logic_runtime_state_correct snd hs"
    by (rule prolog_image_list[OF prolog_checked_entry_read assms])
  then show ?thesis using prolog_stack_image_ranked by metis
qed

lemma prolog_checked_term_rank:
  "cut_rank_term (cut_term_back t) = prolog_public_term t"
  by (induct t) (auto simp: prolog_symbol_image map_map o_def intro!: map_cong)

lemma prolog_checked_query:
  assumes len: "length argv = length modes"
    and ground: "list_all (\<lambda>(t,b). b \<longrightarrow> ground t) (zip argv modes)"
    and operands: "list_all prolog_checked_term argv"
  shows "logic_query (logic_symbol_arity snd) (LogicUser (q,length modes)) modes
    (LAtom (LogicUser (q,length modes)) (map prolog_public_term argv))"
proof -
  have ground_image: "logic_ground (prolog_public_term t) = ground t" for t
    by (simp only: prolog_checked_term_rank[symmetric] cut_rank_ground cut_back_ground)
  show ?thesis using len ground operands
    by (simp add: logic_query_def zip_map1 list_all_iff prolog_checked_term_def ground_image case_prod_unfold)
qed

lemma prolog_defined_clause:
  assumes "lpp_defined P (f,n)"
  shows "\<exists>args. (\<exists>body. (LAtom (f,n) args,body) \<in> set (cut_rank_program (cut_program_back P))) \<and>
    length args = n"
proof -
  obtain ts bs where source: "(Fun (LPCUser f) ts,bs) \<in> set P" "length ts=n"
    using assms unfolding lpp_defined_def list_ex_iff
    by (auto split: term.splits lp_cut_symbol.splits prod.splits; metis term.exhaust lp_cut_symbol.exhaust)
  let ?h = "Fun (LPCUser f) ts"
  have head_member: "(cut_fatom_back ?h,map cut_fgoal_back bs) \<in> set (cut_program_back P)"
    unfolding cut_program_back_def set_map
    by (rule image_eqI[where x="(?h,bs)"]) (simp_all add: source)
  have incl: "(cut_rank_atom (cut_fatom_back ?h), map cut_rank_goal (map cut_fgoal_back bs))
    \<in> set (cut_rank_program (cut_program_back P))"
    unfolding cut_rank_program_def set_map
    by (rule image_eqI[where x="(cut_fatom_back ?h,map cut_fgoal_back bs)"]) (simp only: case_prod_conv, rule head_member)
  show ?thesis using incl source(2) by auto
qed

lemma prolog_checked_dispatch:
  "lpp_no_clear P s \<Longrightarrow> prolog_ordinary (\<lambda>p. p \<in> lpp_builtin_signature)
    (cut_rank_program (cut_program_back P)) (prolog_ranked_stack s)"
  by (induct P s rule: lpp_no_clear.induct)
    (auto simp: lp_cut_state_map_def cut_rank_runtime_atom_def intro: prolog_defined_clause)

fun prolog_supported_row where
  "prolog_supported_row P s (LPPMBase (LPPGIBase (LPPIOrdinary (LPPNOOrdinary a)))) = lpp_no_clear P s"
| "prolog_supported_row P (LPCGoals (LPCAtom (Fun (LPCUser f) [a,b])#gs)#es) (LPPMIs expr) = True"
| "prolog_supported_row P (LPCGoals (LPCAtom (Fun (LPCUser f) [a,b])#gs)#es) (LPPMCompare l r held) = True"
| "prolog_supported_row P s action = False"

fun prolog_check_rows where
  "prolog_check_rows P s [] = True"
| "prolog_check_rows P s ((a,t)#rest) = (prolog_supported_row P s a \<and>
    list_all prolog_checked_entry t \<and> prolog_check_rows P t rest)"

lemma prolog_supported_row_sound:
  assumes "prolog_supported_row P s a" "list_all prolog_checked_entry s"
  shows "prolog_trace_row P s a"
  using assms by (induct P s a rule: prolog_supported_row.induct)
    (auto intro: prolog_trace_row.intros prolog_checked_dispatch dest: prolog_checked_stack_read)

lemma prolog_check_rows_sound:
  fixes P :: "(string,string) lp_cut_program"
  assumes "prolog_check_rows P s trace_steps" "list_all prolog_checked_entry s"
  shows "prolog_trace_rows P s trace_steps"
  using assms
proof (induct trace_steps arbitrary: s)
  case Nil then show ?case by simp
next
  case (Cons row rest)
  obtain a t where row: "row=(a,t)" by (cases row) simp
  have ok: "prolog_supported_row P s a" "list_all prolog_checked_entry t" "prolog_check_rows P t rest"
    using Cons.prems row by simp_all
  have step: "prolog_trace_row P s a" by (rule prolog_supported_row_sound[OF ok(1) Cons.prems(2)])
  have image: "prolog_stack_image t (prolog_ranked_stack t)" using prolog_checked_stack_read[OF ok(2)] by blast
  show ?case using Cons.hyps[OF ok(3,2)] step image by (auto simp: row)
qed

end
