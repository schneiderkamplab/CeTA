theory Prolog_Finite_Disequality_Document
  imports Prolog_Finite_Static_Document "Category_Prolog_Finite_Static_Bridge.Prolog_Finite_Disequality"
begin

fun prolog_with_disequality where
  "prolog_with_disequality A other (LogicGoals (LogicAtom (LAtom p ts) # gs) # es) t =
    (if p = lpp_disequality_predicate then prolog_disequality_step A p (LogicGoals (LogicAtom (LAtom p ts) # gs) # es) t
     else other (LogicGoals (LogicAtom (LAtom p ts) # gs) # es) t)"
| "prolog_with_disequality A other s t = other s t"

lemma prolog_finite_closed_dispatch:
  assumes edge: "prolog_dispatch_step A (\<lambda>f. f\<in>fst ` lpp_builtin_signature) (prolog_with_disequality A other) P s t"
    and live: "t \<noteq> []" and problem: "logic_cut_problem A P q modes"
    and closed: "prolog_closed_predicates names P"
    and supported: "\<And>f. f\<in>set names \<Longrightarrow> f\<in>fst ` lpp_builtin_signature \<Longrightarrow> f=lpp_disequality_predicate"
    and correct: "logic_runtime_state_correct A s" and rational: "list_all logic_rational_choice s"
    and safe: "list_all (prolog_static_choice (\<lambda>f. f\<in>set names)) s"
  shows "(cut_state s,cut_state t) \<in> lpp_atomic_source (cut_program P) lpp_builtin_signature lpp_finite_source_builtin \<and>
    logic_runtime_state_correct A t \<and> list_all logic_rational_choice t \<and> list_all (prolog_static_choice (\<lambda>f. f\<in>set names)) t"
  using edge
proof (cases rule: prolog_dispatch_step.cases)
  case ordinary
  have inactive: "\<And>f ts gs es. s = LogicGoals (LogicAtom (LAtom f ts) # gs) # es \<Longrightarrow> (f,length ts) \<notin> lpp_builtin_signature"
    using ordinary by force
  show ?thesis
    apply (intro conjI)
    apply (rule prolog_closed_cut_edge[OF problem ordinary(2) correct rational safe])
    apply (erule inactive)
    apply (rule logic_cut_step_arity[OF problem ordinary(2) correct])
    apply (rule logic_cut_step_rational[OF ordinary(2) rational])
    apply (rule prolog_static_step_closed[OF ordinary(2) safe])
    apply (rule prolog_closed_predicates_sound[OF closed])
    by assumption+
next
  case (library p ts gs es)
  have pred: "p=lpp_disequality_predicate" using library safe by (auto intro: supported)
  have step: "prolog_disequality_step A lpp_disequality_predicate s t" using library pred by simp
  show ?thesis using prolog_finite_disequality_step[OF step correct rational]
    prolog_finite_disequality_preserves[OF step correct rational safe] by blast
next
  case undefined then show ?thesis using live by simp
qed

definition prolog_finite_disequality_query where
  "prolog_finite_disequality_query names xml = (case prolog_finite_triple_public_query xml of
    Some (P,q,modes) \<Rightarrow> (if logic_cut_problem prolog_source_arity P q modes \<and>
      prolog_closed_predicates names P \<and> q\<in>set names \<and> list_all (\<lambda>f. f=lpp_disequality_predicate \<or> f\<notin>fst ` lpp_builtin_signature) names
      then Some (P,q,modes) else None)
    | None \<Rightarrow> None)"

theorem prolog_finite_disequality_document_termination:
  assumes read: "prolog_finite_disequality_query names xml = Some (P,q,modes)"
  shows "prolog_dispatch_terminates prolog_source_arity (\<lambda>f. f\<in>fst ` lpp_builtin_signature)
    (prolog_with_disequality prolog_source_arity other) P q modes"
proof -
  let ?A = prolog_source_arity
  have accepted: "prolog_finite_triple_public_query xml = Some (P,q,modes)"
    and problem: "logic_cut_problem ?A P q modes" and closed: "prolog_closed_predicates names P"
    and name: "q\<in>set names" and supported: "\<And>f. f\<in>set names \<Longrightarrow> f\<in>fst ` lpp_builtin_signature \<Longrightarrow> f=lpp_disequality_predicate"
    using read by (auto simp: prolog_finite_disequality_query_def list_all_iff split: option.splits prod.splits if_splits)
  show ?thesis
  proof (unfold prolog_dispatch_terminates_def, clarify)
    fix ts run assume query: "logic_query (logic_symbol_arity ?A) (LogicUser q) modes (LAtom (LogicUser q) ts)"
      and start: "run 0 = [LogicGoals [LogicAtom (LAtom q (map logic_embed ts))]]"
      and steps: "\<forall>n. prolog_dispatch_step ?A (\<lambda>f. f\<in>fst ` lpp_builtin_signature) (prolog_with_disequality ?A other) P (run n) (run (Suc n))"
    note edge = steps[rule_format]
    have empty: "\<not>logic_cut_step ?A logic_rational P [] t" for t by (auto elim: logic_cut_step.cases)
    have nonempty: "run n \<noteq> []" for n
    proof
      assume eq: "run n = []"
      from edge[of n,unfolded eq] empty show False by (cases rule: prolog_dispatch_step.cases) auto
    qed
    note dispatch = prolog_finite_closed_dispatch[OF edge nonempty problem closed supported]
    have inv: "logic_runtime_state_correct ?A (run n) \<and> list_all logic_rational_choice (run n) \<and>
      list_all (prolog_static_choice (\<lambda>f. f\<in>set names)) (run n)" for n
    proof (induct n)
      case 0 show ?case using query start name by (auto simp: logic_query_def list_all_iff logic_embed_rational)
    next
      case (Suc n) thus ?case using dispatch[of n] by blast
    qed
    let ?edges = "range (\<lambda>n. (run n,run (Suc n)))"
    have sim: "(cut_state s,cut_state t) \<in> lpp_atomic_source (cut_program P) lpp_builtin_signature lpp_finite_source_builtin"
      if mem: "(s,t) \<in> ?edges" and "\<not> lpp_builtin_domain_bad lpp_builtin_signature lpp_finite_source_domain (cut_state s)" for s t
    proof -
      obtain n where eq: "s = run n" "t = run (Suc n)" using mem by auto
      show ?thesis using inv[of n] dispatch[of n] unfolding eq by blast
    qed
    note sn = prolog_finite_triple_public_execution[OF accepted query, where other="?edges", OF sim]
    have sn_run: "SN_on ?edges {run 0}" unfolding start by (rule SN_on_subset1[OF sn]) auto
    have chain: "\<forall>n. (run n,run (Suc n)) \<in> ?edges" by (intro allI) (rule range_eqI, rule refl)
    have "\<exists>f. f 0 \<in> {run 0} \<and> (\<forall>n. (f n,f (Suc n)) \<in> ?edges)"
      by (rule exI[of _ run]) (simp add: chain)
    with sn_run show False unfolding SN_on_def by blast
  qed
qed

end
