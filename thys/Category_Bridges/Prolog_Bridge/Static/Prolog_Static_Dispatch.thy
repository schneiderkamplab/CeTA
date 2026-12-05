theory Prolog_Static_Dispatch
  imports "Category_Specifications.Prolog_Dispatch_Spec"
begin

fun prolog_static_goal where
  "prolog_static_goal allowed (LogicAtom a) = allowed (logic_predicate a)"
| "prolog_static_goal allowed (LogicMeta t) = False"
| "prolog_static_goal allowed _ = True"

definition prolog_closed_predicates where
  "prolog_closed_predicates names P = list_all (\<lambda>(h,body).
    logic_predicate h \<in> set names \<longrightarrow> list_all (prolog_static_goal (\<lambda>f. f \<in> set names)) body) P"

lemma prolog_closed_predicates_sound:
  "prolog_closed_predicates names P \<Longrightarrow> (h,body) \<in> set P \<Longrightarrow> logic_predicate h \<in> set names \<Longrightarrow>
   list_all (prolog_static_goal (\<lambda>f. f \<in> set names)) body"
  by (auto simp: prolog_closed_predicates_def list_all_iff)

fun prolog_static_choice where
  "prolog_static_choice allowed (LogicGoals gs) = list_all (prolog_static_goal allowed) gs"
| "prolog_static_choice allowed (LogicClause gs i m) = list_all (prolog_static_goal allowed) gs"
| "prolog_static_choice allowed (LogicBarrier m) = True"

lemma prolog_static_atom_map[simp]: "logic_predicate (logic_atom_map f a) = logic_predicate a"
  by (cases a) simp

lemma prolog_static_map[simp]:
  "prolog_static_goal allowed (logic_goal_map f g) = prolog_static_goal allowed g"
  by (cases g) (auto split: logic_atom.splits)

lemma prolog_static_bind[simp]:
  "prolog_static_goal allowed (logic_bind_cut m f g) = prolog_static_goal allowed g"
  by (cases g) (auto split: logic_atom.splits)

lemma prolog_static_prune:
  "list_all (prolog_static_choice allowed) s \<Longrightarrow> list_all (prolog_static_choice allowed) (logic_prune m s)"
  by (induct s) (auto split: logic_choice.splits if_splits)

lemma prolog_static_admin:
  "logic_admin s = Some t \<Longrightarrow> list_all (prolog_static_choice allowed) s \<Longrightarrow>
   list_all (prolog_static_choice allowed) t"
  by (induct s rule: logic_admin.induct) (auto split: logic_goal.splits intro: prolog_static_prune)

lemma prolog_static_step_closed:
  assumes edge: "logic_cut_step A d P s t" and safe: "list_all (prolog_static_choice allowed) s"
    and program: "\<And>h body. (h,body)\<in>set P \<Longrightarrow> allowed (logic_predicate h) \<Longrightarrow> list_all (prolog_static_goal allowed) body"
  shows "list_all (prolog_static_choice allowed) t"
proof -
  have body: "c < length P \<Longrightarrow> allowed (logic_predicate (fst (P!c))) \<Longrightarrow> g\<in>set (snd (P!c)) \<Longrightarrow> prolog_static_goal allowed g" for c g
    using program[of "fst (P!c)" "snd (P!c)"] by (simp add: list_all_iff)
  have predicate: "logic_mgu D a (logic_atom_map f h) u \<Longrightarrow> allowed (logic_predicate a) \<Longrightarrow> allowed (logic_predicate h)" for D a f h u
    by (metis logic_mgu_def prolog_static_atom_map)
  show ?thesis using edge safe
    apply (cases rule: logic_cut_step.cases)
    subgoal by (rule prolog_static_admin) assumption+
    subgoal by (auto simp: list_all_iff)
    subgoal for c r a gs u m es
      using body[of c] predicate[of _ a _ "fst (P!c)" u]
      by (auto simp: list_all_iff)
    by (auto simp: list_all_iff)
qed

lemma prolog_static_step:
  assumes edge: "logic_cut_step A d P s t" and safe: "list_all (prolog_static_choice allowed) s"
    and program: "\<And>h body. (h,body)\<in>set P \<Longrightarrow> list_all (prolog_static_goal allowed) body"
  shows "list_all (prolog_static_choice allowed) t"
  by (rule prolog_static_step_closed[OF edge safe]) (auto intro: program)

theorem prolog_static_termination_of_closed_cut:
  assumes program: "\<And>h body. (h,body)\<in>set P \<Longrightarrow> allowed (logic_predicate h) \<Longrightarrow> list_all (prolog_static_goal allowed) body"
    and query: "allowed q" and disjoint: "\<And>f. allowed f \<Longrightarrow> \<not>reserved f"
    and cut: "lp_cut_rational_terminates A P q modes"
  shows "prolog_dispatch_terminates A reserved builtin P q modes"
proof (unfold prolog_dispatch_terminates_def, rule notI)
  assume "\<exists>ts run. logic_query (logic_symbol_arity A) (LogicUser q) modes (LAtom (LogicUser q) ts) \<and>
    run 0 = [LogicGoals [LogicAtom (LAtom q (map logic_embed ts))]] \<and>
    (\<forall>n. prolog_dispatch_step A reserved builtin P (run n) (run (Suc n)))"
  then obtain ts run where admissible: "logic_query (logic_symbol_arity A) (LogicUser q) modes (LAtom (LogicUser q) ts)"
    and initial: "run 0 = [LogicGoals [LogicAtom (LAtom q (map logic_embed ts))]]"
    and edge: "\<And>n. prolog_dispatch_step A reserved builtin P (run n) (run (Suc n))" by blast
  have empty: "\<not>logic_cut_step A logic_rational P [] t" for t by (auto elim: logic_cut_step.cases)
  have nonempty: "run n \<noteq> []" for n
  proof
    assume eq: "run n = []"
    from edge[of n,unfolded eq] empty show False by (cases rule: prolog_dispatch_step.cases) auto
  qed
  have ordinary: "logic_cut_step A logic_rational P (run n) (run (Suc n))"
    if safe: "list_all (prolog_static_choice allowed) (run n)" for n
    using edge[of n] safe by (cases rule: prolog_dispatch_step.cases) (auto dest: disjoint simp: nonempty)
  have safe: "list_all (prolog_static_choice allowed) (run n)" for n
    by (induct n) (use initial query in simp, metis ordinary prolog_static_step_closed program)
  show False using cut admissible initial ordinary safe
    unfolding lp_cut_rational_terminates_def logic_cut_terminates_in_def by blast
qed

theorem prolog_static_termination_of_cut:
  assumes program: "\<And>h body. (h,body)\<in>set P \<Longrightarrow> list_all (prolog_static_goal allowed) body"
    and query: "allowed q" and disjoint: "\<And>f. allowed f \<Longrightarrow> \<not>reserved f"
    and cut: "lp_cut_rational_terminates A P q modes"
  shows "prolog_dispatch_terminates A reserved builtin P q modes"
  by (rule prolog_static_termination_of_closed_cut[where allowed=allowed, OF _ query disjoint cut]) (auto intro: program)

end
