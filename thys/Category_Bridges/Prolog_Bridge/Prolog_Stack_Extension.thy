theory Prolog_Stack_Extension
  imports Prolog_Public_Loop
begin

definition prolog_stack_marks where
  "prolog_stack_marks es = \<Union>(logic_choice_marks ` set es)"

lemma prolog_prune_append:
  "\<exists>ds. logic_prune m (es@bs) = logic_prune m es @ ds \<and> set ds \<subseteq> set bs"
proof (induct es)
  case Nil
  have "set (logic_prune m bs) \<subseteq> set bs"
    by (induct bs) (auto split: logic_choice.splits if_splits)
  then show ?case by auto
next
  case (Cons e es) then show ?case by (cases e; auto)
qed

lemma prolog_admin_append:
  assumes "logic_admin s = Some t"
  shows "\<exists>ds. logic_admin (s@bs) = Some (t@ds) \<and> set ds \<subseteq> set bs"
  using assms by (induct s rule: logic_admin.induct)
    (auto split: logic_goal.splits dest: sym intro: exI[of _ bs]
      simp: prolog_prune_append)

lemma prolog_numeric_append:
  "prolog_numeric_step sig s t \<Longrightarrow> prolog_numeric_step sig (s@bs) (t@bs)"
  apply (induct rule: prolog_numeric_step.induct)
  subgoal for cmp x y held a b S gs es
    using prolog_numeric_step.compare[where cmp=cmp and x=x and y=y and held=held and a=a and b=b and S=S and gs=gs and es="es@bs"]
    by (cases held; simp)
  subgoal by (simp only: append_Cons; rule prolog_numeric_step.assign_var)
  subgoal by (simp only: append_Cons; rule prolog_numeric_step.assign_equal)
  subgoal by (simp only: append_Cons; rule prolog_numeric_step.assign_fail)
  done

lemma prolog_ordinary_append:
  assumes "s \<noteq> []" "prolog_ordinary reserved P s"
  shows "prolog_ordinary reserved P (s@bs)"
  using assms by (induct reserved P s rule: prolog_ordinary.induct; simp_all)

lemma prolog_cut_append:
  assumes edge: "logic_cut_step A D P s t"
    and disjoint: "prolog_stack_marks t \<inter> prolog_stack_marks bs = {}"
  shows "\<exists>ds. logic_cut_step A D P (s@bs) (t@ds) \<and> set ds \<subseteq> set bs"
  using edge disjoint
proof (induct rule: logic_cut_step.induct)
  case (admin s t)
  then show ?case using prolog_admin_append[of s t bs] by (blast intro: logic_cut_step.admin)
next
  case (case_call m f ts gs es)
  then have "logic_fresh_mark m (LogicGoals (LogicAtom (LAtom f ts)#gs)#(es@bs))"
    by (auto simp: logic_fresh_mark_def prolog_stack_marks_def)
  then show ?case using logic_cut_step.case_call[where A=A and D=D and P=P and es="es@bs" and m=m and f=f and ts=ts and gs=gs]
    by (auto intro!: exI[of _ bs])
next
  case (meta m f ts gs es body)
  then have "logic_fresh_mark m (LogicGoals (LogicMeta (LFun f ts)#gs)#(es@bs))"
    by (auto simp: logic_fresh_mark_def prolog_stack_marks_def)
  with meta show ?case by (auto intro!: exI[of _ bs] logic_cut_step.meta)
qed (auto simp only: append_Cons intro!: exI[of _ bs] conjI subset_refl intro: logic_cut_step.intros)

lemma prolog_execution_append:
  assumes edge: "prolog_execution_step A reserved sig P s t"
    and disjoint: "prolog_stack_marks t \<inter> prolog_stack_marks bs = {}"
  shows "\<exists>ds. prolog_execution_step A reserved sig P (s@bs) (t@ds) \<and> set ds \<subseteq> set bs"
  using edge
proof cases
  case ordinary
  have "s \<noteq> []" using ordinary(2) by (cases rule: logic_cut_step.cases; auto)
  with ordinary have guard: "prolog_ordinary reserved P (s@bs)" using prolog_ordinary_append by blast
  show ?thesis using prolog_cut_append[OF ordinary(2) disjoint] guard
    by (blast intro: prolog_execution_step.ordinary)
next
  case numeric then show ?thesis using prolog_numeric_append[where bs=bs]
    by (blast intro: prolog_execution_step.numeric)
qed

fun prolog_public_trace where
  "prolog_public_trace R s [] t = (s=t)"
| "prolog_public_trace R s (u#us) t = (R s u \<and> prolog_public_trace R u us t)"

lemma prolog_trace_append:
  assumes path: "prolog_public_trace (prolog_execution_step A reserved sig P) s us t"
    and fresh: "\<And>u. u \<in> set us \<Longrightarrow> prolog_stack_marks u \<inter> prolog_stack_marks bs = {}"
  shows "\<exists>ds. rtranclp (prolog_execution_step A reserved sig P) (s@bs) (t@ds) \<and> set ds \<subseteq> set bs"
  using path fresh
proof (induct us arbitrary: s bs)
  case Nil then show ?case by auto
next
  case (Cons u us)
  obtain bs' where edge: "prolog_execution_step A reserved sig P (s@bs) (u@bs')"
    and subset: "set bs' \<subseteq> set bs"
    using prolog_execution_append[of A reserved sig P s u bs] Cons.prems by auto
  have fresh': "prolog_stack_marks w \<inter> prolog_stack_marks bs' = {}" if "w \<in> set us" for w
    using Cons.prems(2)[of w] subset that by (auto simp: prolog_stack_marks_def)
  obtain ds where tail: "rtranclp (prolog_execution_step A reserved sig P) (u@bs') (t@ds)"
    and "set ds \<subseteq> set bs'" using Cons.hyps[of u bs'] Cons.prems(1) fresh' by auto
  with edge tail subset show ?case by (blast intro: converse_rtranclp_into_rtranclp)
qed

lemma prolog_trace_append_progress:
  assumes path: "prolog_public_trace (prolog_execution_step A reserved sig P) s (u#us) t"
    and fresh: "\<And>w. w \<in> set (u#us) \<Longrightarrow> prolog_stack_marks w \<inter> prolog_stack_marks bs = {}"
  shows "\<exists>ds. tranclp (prolog_execution_step A reserved sig P) (s@bs) (t@ds)"
proof -
  obtain bs' where edge: "prolog_execution_step A reserved sig P (s@bs) (u@bs')"
    and subset: "set bs' \<subseteq> set bs"
    using prolog_execution_append[of A reserved sig P s u bs] path fresh by auto
  have fresh': "prolog_stack_marks w \<inter> prolog_stack_marks bs' = {}" if "w \<in> set us" for w
    using fresh[of w] subset that by (auto simp: prolog_stack_marks_def)
  have rest: "prolog_public_trace (prolog_execution_step A reserved sig P) u us t" using path by simp
  show ?thesis using prolog_trace_append[OF rest fresh'] edge by (blast intro: rtranclp_into_tranclp2)
qed

end
