theory Prolog_Finite_Static_Document
  imports "Category_Prolog_Finite_Numeric_Bridge.Prolog_Finite_Triple_Public_Checker"
    "Category_Prolog_Finite_Static_Bridge.Prolog_Finite_Static"
begin

definition prolog_source_arity :: "string \<Rightarrow> nat" where
  "prolog_source_arity xs = (case nat_of_string (takeWhile (\<lambda>c. c \<noteq> CHR '':'') xs) of
     Inr n \<Rightarrow> n | Inl _ \<Rightarrow> 0)"

definition prolog_finite_static_query where
  "prolog_finite_static_query names xml = (case prolog_finite_triple_public_query xml of
    Some (P,q,modes) \<Rightarrow> (if logic_cut_problem prolog_source_arity P q modes \<and>
      prolog_closed_predicates names P \<and> q\<in>set names \<and> list_all (\<lambda>f. f\<notin>fst ` lpp_builtin_signature) names
      then Some (P,q,modes) else None)
    | None \<Rightarrow> None)"

theorem prolog_finite_static_termination:
  assumes accepted: "prolog_finite_triple_public_query xml = Some (P,q,modes)"
    and problem: "logic_cut_problem A P q modes" and closed: "prolog_closed_predicates names P"
    and query_name: "q \<in> set names" and ordinary: "\<And>f n. f\<in>set names \<Longrightarrow> (f,n) \<notin> lpp_builtin_signature"
  shows "prolog_dispatch_terminates A (\<lambda>f. f\<in>fst ` lpp_builtin_signature) builtin P q modes"
proof (rule prolog_static_termination_of_closed_cut[where allowed="\<lambda>f. f\<in>set names"])
  show "\<And>h body. (h,body)\<in>set P \<Longrightarrow> logic_predicate h \<in> set names \<Longrightarrow>
      list_all (prolog_static_goal (\<lambda>f. f\<in>set names)) body"
    by (rule prolog_closed_predicates_sound[OF closed])
  show "q\<in>set names" using query_name .
  show "\<And>f. f\<in>set names \<Longrightarrow> f\<notin>fst ` lpp_builtin_signature" using ordinary by force
  show "lp_cut_rational_terminates A P q modes"
  proof (unfold lp_cut_rational_terminates_def logic_cut_terminates_in_def, clarify)
    fix ts run assume query: "logic_query (logic_symbol_arity A) (LogicUser q) modes (LAtom (LogicUser q) ts)"
      and start: "run 0 = [LogicGoals [LogicAtom (LAtom q (map logic_embed ts))]]"
      and steps: "\<forall>n. logic_cut_step A logic_rational P (run n) (run (Suc n))"
    have correct: "logic_runtime_state_correct A (run n)" for n
      by (rule logic_cut_run_arity[OF problem _ _, where D=logic_rational]) (use query start steps in \<open>auto simp: logic_query_def list_all_iff\<close>)
    have rat: "list_all logic_rational_choice (run n)" for n
      by (induct n) (simp add: start list_all_iff logic_embed_rational, metis steps logic_cut_step_rational)
    have safe: "list_all (prolog_static_choice (\<lambda>f. f\<in>set names)) (run n)" for n
      by (induct n) (simp add: start query_name, metis steps prolog_static_step_closed prolog_closed_predicates_sound[OF closed])
    let ?edges = "range (\<lambda>n. (run n,run (Suc n)))"
    have sim: "(cut_state s,cut_state t) \<in> lpp_atomic_source (cut_program P) lpp_builtin_signature lpp_finite_source_builtin"
      if mem: "(s,t) \<in> ?edges" and "\<not> lpp_builtin_domain_bad lpp_builtin_signature lpp_finite_source_domain (cut_state s)" for s t
    proof -
      obtain n where eq: "s = run n" "t = run (Suc n)" using mem by auto
      show ?thesis unfolding eq by (rule prolog_static_cut_edge[OF problem _ correct rat safe ordinary]) (use steps in auto)
    qed
    note sn = prolog_finite_triple_public_execution[OF accepted query, where other="?edges", OF sim]
    have sn_run: "SN_on ?edges {run 0}" unfolding start by (rule SN_on_subset1[OF sn]) auto
    have chain: "\<forall>n. (run n,run (Suc n)) \<in> ?edges" by (intro allI) (rule range_eqI, rule refl)
    have "\<exists>f. f 0 \<in> {run 0} \<and> (\<forall>n. (f n,f (Suc n)) \<in> ?edges)"
      by (rule exI[of _ run]) (simp add: chain)
    with sn_run show False unfolding SN_on_def by blast
  qed
qed

theorem prolog_finite_static_document_termination:
  assumes "prolog_finite_static_query names xml = Some (P,q,modes)"
  shows "prolog_dispatch_terminates prolog_source_arity (\<lambda>f. f\<in>fst ` lpp_builtin_signature) builtin P q modes"
  by (rule prolog_finite_static_termination[where names=names and xml=xml])
    (use assms in \<open>auto simp: prolog_finite_static_query_def list_all_iff split: option.splits prod.splits if_splits\<close>)+

end
