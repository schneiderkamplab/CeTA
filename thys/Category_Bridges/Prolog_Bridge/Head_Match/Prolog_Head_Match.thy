theory Prolog_Head_Match
  imports "Category_Prolog_Finite_Triple_Bridge.Prolog_Finite_Triple_Calls"
    "Category_Specifications.Prolog_Head_Match_Spec" "Category_Properties.LP_Rational_Unification"
    "Category_Properties.LP_Rational_Factorization" "Category_Properties.LP_Freshening_Properties"
begin

lemma prolog_failed_renamed_head:
  assumes index: "c < length P" and head: "fst (P!c) = LAtom h us"
    and valid: "prolog_match_domain A (LFun (LogicUser f) ts)"
    and ranked: "logic_tree_arity_correct (logic_symbol_arity A) (logic_embed (SFun (LogicUser h) us))"
    and apart: "logic_freshening r (ts @ concat (map logic_goal_terms gs))
      (us @ concat (map logic_goal_terms (snd (P!c))))"
    and fails: "\<nexists>u. logic_substitution_in (prolog_match_domain A) u \<and>
      logic_atom_map (logic_subst u) (LAtom f ts) =
      logic_atom_map (logic_subst u \<circ> logic_eval (LVar \<circ> r)) (LAtom h us)"
  shows "prolog_failed_head A P (LogicClause (LogicAtom (LAtom f ts)#gs) c m#es) es"
proof (rule prolog_failed_head.backtrack[OF index head _ _ ranked])
  show "logic_tree_arity_correct (logic_symbol_arity A) (LFun (LogicUser f) ts)" using valid by simp
  show "logic_rational (LFun (LogicUser f) ts)" using valid by simp
  show "\<not> prolog_common_instance A (LFun (LogicUser f) ts) (logic_embed (SFun (LogicUser h) us))"
  proof
    assume "prolog_common_instance A (LFun (LogicUser f) ts) (logic_embed (SFun (LogicUser h) us))"
    then obtain s v where ds: "logic_substitution_in (prolog_match_domain A) s"
      and dv: "logic_substitution_in (prolog_match_domain A) v"
      and eq: "logic_subst s (LFun (LogicUser f) ts) = logic_subst v (logic_embed (SFun (LogicUser h) us))"
      unfolding prolog_common_instance_def logic_substitution_in_def by blast
    have atoms: "logic_atom_map (logic_subst s) (LAtom f ts) = logic_atom_map (logic_eval v) (LAtom h us)"
      using eq by (simp add: comp_def)
    have fresh: "logic_freshening r (logic_arguments (LAtom f ts) @ concat (map logic_goal_terms gs))
      (logic_arguments (LAtom h us) @ concat (map logic_goal_terms (snd (P!c))))" using apart by simp
    from logic_fresh_unifier[OF fresh ds dv atoms] fails show False by blast
  qed
qed

lemma prolog_pending_subst_agree:
  assumes eq: "\<And>x. x\<in>set (concat (map logic_goal_terms gs)) \<Longrightarrow> logic_subst u x = logic_subst v x"
    and mem: "t\<in>prolog_pending_terms gs"
  shows "logic_subst u t = logic_subst v t"
proof -
  obtain g where g: "g\<in>set gs" "t\<in>set (prolog_match_terms prolog_call_tree id g)" using mem by auto
  have same: "x\<in>set (logic_goal_terms g) \<Longrightarrow> logic_subst u x = logic_subst v x" for x
    by (rule eq) (use g(1) in auto)
  show ?thesis using g(2) same by (cases g) (auto intro!: map_cong)
qed

lemma prolog_body_subst_agree:
  assumes eq: "\<And>x. x\<in>set (concat (map logic_goal_terms bs)) \<Longrightarrow> logic_eval u x = logic_eval v x"
    and mem: "t\<in>prolog_body_terms bs"
  shows "logic_subst u t = logic_subst v t"
proof -
  obtain g where g: "g\<in>set bs" "t\<in>set (prolog_match_terms prolog_head_tree logic_embed g)" using mem by auto
  have same: "x\<in>set (logic_goal_terms g) \<Longrightarrow> logic_eval u x = logic_eval v x" for x
    by (rule eq) (use g(1) in auto)
  show ?thesis using g(2) same by (cases g) (auto simp: o_def intro!: map_cong)
qed

lemma prolog_scoped_match_of_renamed_mgu:
  assumes apart: "logic_freshening r (logic_arguments a @ concat (map logic_goal_terms gs))
      (logic_arguments h @ concat (map logic_goal_terms bs))"
    and mgu: "logic_mgu D a (logic_atom_map (logic_eval (LVar \<circ> r)) h) s"
  shows "prolog_scoped_match D (prolog_call_tree a) (prolog_head_tree h)
    (prolog_pending_terms gs) (prolog_body_terms bs) s (s \<circ> r)"
proof -
  have ds: "logic_substitution_in D s" and eq: "logic_atom_map (logic_subst s) a = logic_atom_map (logic_eval (s \<circ> r)) h"
    using mgu unfolding logic_mgu_def by (auto simp: logic_atom_map_comp logic_subst_composition o_def)
  have tree: "logic_subst s (prolog_call_tree a) = logic_subst (s \<circ> r) (prolog_head_tree h)"
    using eq by (cases a; cases h) (simp add: o_def)
  show ?thesis unfolding prolog_scoped_match_def
  proof (intro conjI allI impI)
    show "logic_substitution_in D s" using ds .
    show "logic_substitution_in D (s \<circ> r)" using ds by (simp add: logic_substitution_in_def)
    show "logic_subst s (prolog_call_tree a) = logic_subst (s \<circ> r) (prolog_head_tree h)" using tree .
    fix u v assume du: "logic_substitution_in D u" and dv: "logic_substitution_in D v"
      and unified: "logic_subst u (prolog_call_tree a) = logic_subst v (prolog_head_tree h)"
    obtain w where dw: "logic_substitution_in D w"
      and caller: "\<And>x. x\<in>set (logic_arguments a @ concat (map logic_goal_terms gs)) \<Longrightarrow> logic_subst w x = logic_subst u x"
      and clause: "\<And>x. x\<in>set (logic_arguments h @ concat (map logic_goal_terms bs)) \<Longrightarrow>
        logic_subst w (logic_eval (LVar \<circ> r) x) = logic_eval v x"
      by (rule logic_freshening_substitution[OF apart du dv]) blast
    have rhs: "logic_eval (w \<circ> r) x = logic_eval v x" if "x\<in>set (logic_arguments h @ concat (map logic_goal_terms bs))" for x
      using clause[OF that] by (simp add: logic_subst_composition o_def)
    have left: "logic_atom_map (logic_subst w) a = logic_atom_map (logic_subst u) a"
      by (rule logic_atom_map_equal_on) (simp add: caller)
    have right: "logic_atom_map (logic_eval (w \<circ> r)) h = logic_atom_map (logic_eval v) h"
      by (rule logic_atom_map_equal_on) (simp add: rhs)
    have atoms: "logic_atom_map (logic_subst u) a = logic_atom_map (logic_eval v) h"
      using unified by (cases a; cases h) (simp add: o_def)
    have match: "logic_atom_map (logic_subst w) a = logic_atom_map (logic_subst w) (logic_atom_map (logic_eval (LVar \<circ> r)) h)"
      using left right atoms by (simp add: logic_atom_map_comp logic_subst_composition o_def)
    obtain k where fac: "\<And>x. w x = logic_subst k (s x)"
      using mgu dw match unfolding logic_mgu_def by blast
    have pending: "logic_subst w t = logic_subst u t" if "t\<in>insert (prolog_call_tree a) (prolog_pending_terms gs)" for t
    proof (cases "t = prolog_call_tree a")
      case True then show ?thesis using left by (cases a) simp
    next
      case False then have mem: "t\<in>prolog_pending_terms gs" using that by blast
      show ?thesis by (rule prolog_pending_subst_agree[OF _ mem]) (simp add: caller)
    qed
    have body: "logic_subst (w \<circ> r) t = logic_subst v t" if "t\<in>insert (prolog_head_tree h) (prolog_body_terms bs)" for t
    proof (cases "t = prolog_head_tree h")
      case True then show ?thesis using right by (cases h) (simp add: o_def)
    next
      case False then have mem: "t\<in>prolog_body_terms bs" using that by blast
      show ?thesis by (rule prolog_body_subst_agree[OF _ mem]) (simp add: rhs)
    qed
    show "\<exists>k. (\<forall>t\<in>insert (prolog_call_tree a) (prolog_pending_terms gs). logic_subst k (logic_subst s t) = logic_subst u t) \<and>
       (\<forall>t\<in>insert (prolog_head_tree h) (prolog_body_terms bs). logic_subst k (logic_subst (s \<circ> r) t) = logic_subst v t)"
      by (intro exI[of _ k]) (simp add: logic_subst_composition fac[symmetric] o_def pending body[unfolded o_def])
  qed
qed

lemma prolog_successful_renamed_head:
  assumes index: "c < length P" and head: "P!c = (h,bs)"
    and apart: "logic_freshening r (logic_arguments a @ concat (map logic_goal_terms gs))
      (logic_arguments h @ concat (map logic_goal_terms bs))"
    and valid: "\<forall>t\<in>insert (prolog_call_tree a) (prolog_pending_terms gs) \<union>
      insert (prolog_head_tree h) (prolog_body_terms bs). prolog_match_domain A t"
    and mgu: "logic_mgu (prolog_match_domain A) a (logic_atom_map (logic_eval (LVar \<circ> r)) h) s"
  shows "prolog_successful_head A P (LogicClause (LogicAtom a#gs) c m#es)
      (LogicGoals (map (logic_bind_cut m (logic_subst s \<circ> logic_eval (LVar \<circ> r))) bs @ map (logic_goal_map (logic_subst s)) gs)#es)"
proof -
  have fn: "logic_subst s \<circ> logic_eval (LVar \<circ> r) = logic_eval (s \<circ> r)"
    by (rule ext) (simp add: logic_subst_composition o_def)
  show ?thesis unfolding fn by (rule prolog_successful_head.resolve[OF index head valid prolog_scoped_match_of_renamed_mgu[OF apart mgu]])
qed

lemma prolog_project_unifiers:
  assumes ar: "logic_tree_arity_correct (logic_symbol_arity A) a"
    and br: "logic_tree_arity_correct (logic_symbol_arity A) b"
    and ra: "logic_rational a" and rb: "logic_rational b"
    and eq: "logic_subst s a = logic_subst r b"
  shows "\<exists>u v. logic_substitution_in (\<lambda>t. logic_tree_arity_correct (logic_symbol_arity A) t \<and> logic_rational t) u \<and> logic_substitution_in (\<lambda>t. logic_tree_arity_correct (logic_symbol_arity A) t \<and> logic_rational t) v \<and>
    logic_subst u a = logic_subst v b \<and> (s=r \<longrightarrow> u=v)"
proof -
  let ?N = "logic_subst s ` {u. logic_subtree u a} \<union> logic_subst r ` {u. logic_subtree u b}"
  let ?p = "logic_finite_projection ?N undefined"
  let ?rank = "logic_arity_project (logic_symbol_arity A) undefined"
  have fin: "finite ?N" using ra rb by (simp add: logic_rational_def)
  have l: "?p (logic_subst s a) = logic_subst (?p \<circ> s) a"
    by (rule logic_finite_projection_subst) auto
  have rr: "?p (logic_subst r b) = logic_subst (?p \<circ> r) b"
    by (rule logic_finite_projection_subst) auto
  have same: "logic_subst (?rank \<circ> (?p \<circ> s)) a = logic_subst (?rank \<circ> (?p \<circ> r)) b"
    using eq l rr by (metis logic_arity_project_subst ar br)
  show ?thesis
    by (rule exI[of _ "?rank \<circ> (?p \<circ> s)"], rule exI[of _ "?rank \<circ> (?p \<circ> r)"])
      (simp add: same logic_substitution_in_def logic_arity_project_correct
        logic_arity_project_rational logic_finite_projection_rational[OF fin])
qed

lemma prolog_rational_common_instance:
  assumes ar: "logic_tree_arity_correct (logic_symbol_arity A) a"
    and br: "logic_tree_arity_correct (logic_symbol_arity A) b"
    and ra: "logic_rational a" and rb: "logic_rational b"
    and eq: "logic_subst s a = logic_subst r b"
  shows "prolog_common_instance A a b"
  using prolog_project_unifiers[OF ar br ra rb eq] unfolding prolog_common_instance_def by blast

lemma prolog_standalone_unifiable_iff:
  fixes a b :: "('f logic_symbol,string) logic_tree"
  assumes ar: "logic_tree_arity_correct (logic_symbol_arity A) a" and ra: "logic_rational a"
    and br: "logic_tree_arity_correct (logic_symbol_arity A) b" and rb: "logic_rational b"
  shows "prolog_unifiable A a b \<longleftrightarrow> (\<exists>s :: string \<Rightarrow> ('f lp_cut_symbol,string) lp_iterm.
    lp_isubst (cut_tree a) s = lp_isubst (cut_tree b) s)"
proof
  assume "prolog_unifiable A a b"
  then obtain s where eq: "logic_subst s a = logic_subst s b" unfolding prolog_unifiable_def by blast
  show "\<exists>s :: string \<Rightarrow> ('f lp_cut_symbol,string) lp_iterm. lp_isubst (cut_tree a) s = lp_isubst (cut_tree b) s"
    by (rule exI[of _ "cut_tree \<circ> s"]) (simp only: cut_tree_subst[symmetric] eq)
next
  assume "\<exists>s :: string \<Rightarrow> ('f lp_cut_symbol,string) lp_iterm. lp_isubst (cut_tree a) s = lp_isubst (cut_tree b) s"
  then obtain s :: "string \<Rightarrow> ('f lp_cut_symbol,string) lp_iterm" where eq: "lp_isubst (cut_tree a) s = lp_isubst (cut_tree b) s" by blast
  have dec: "logic_subst (cut_tree_back \<circ> s) a = logic_subst (cut_tree_back \<circ> s) b"
    by (subst cut_tree_injective[symmetric]) (simp add: cut_tree_subst eq o_def)
  from prolog_project_unifiers[OF ar br ra rb dec] show "prolog_unifiable A a b"
    unfolding prolog_unifiable_def by auto
qed

lemma prolog_standalone_unification_failure:
  fixes A :: "'f arity"
  assumes "prolog_unification_failure A s t"
  shows "(cut_state s,cut_state t) \<in> lpp_atomic_source P B U"
  using assms
proof (cases rule: prolog_unification_failure.cases)
  case (backtrack a b gs)
  have no: "\<not>(\<exists>sigma :: string \<Rightarrow> ('f lp_cut_symbol,string) lp_iterm. lp_isubst (cut_tree a) sigma = lp_isubst (cut_tree b) sigma)"
    using backtrack prolog_standalone_unifiable_iff[where A=A and a=a and b=b] by blast
  from backtrack lp_cut_mgu_source.unify_fail[OF no, where gs="map cut_igoal gs" and es="cut_state t" and P=P]
  show ?thesis by (auto simp: lpp_builtin_active_def intro: lpp_atomic_source.base)
qed

lemma prolog_common_instance_iff:
  fixes a :: "('f logic_symbol,string) logic_tree" and h :: "('f logic_symbol,string) fo_term"
  assumes ar: "logic_tree_arity_correct (logic_symbol_arity A) a" and ra: "logic_rational a"
    and br: "logic_tree_arity_correct (logic_symbol_arity A) (logic_embed h)"
  shows "prolog_common_instance A a (logic_embed h) \<longleftrightarrow> (\<exists>sigma rho :: string \<Rightarrow> ('f lp_cut_symbol,string) lp_iterm.
    lp_isubst (cut_tree a) sigma = lp_ieval (cut_term h) rho)"
proof
  assume "prolog_common_instance A a (logic_embed h)"
  then obtain s r where eq: "logic_subst s a = logic_eval r h" unfolding prolog_common_instance_def by blast
  show "\<exists>sigma rho :: string \<Rightarrow> ('f lp_cut_symbol,string) lp_iterm. lp_isubst (cut_tree a) sigma = lp_ieval (cut_term h) rho"
    by (rule exI[of _ "cut_tree \<circ> s"], rule exI[of _ "cut_tree \<circ> r"])
      (simp only: cut_tree_subst[symmetric] cut_tree_eval[symmetric] eq)
next
  assume "\<exists>sigma rho :: string \<Rightarrow> ('f lp_cut_symbol,string) lp_iterm. lp_isubst (cut_tree a) sigma = lp_ieval (cut_term h) rho"
  then obtain sigma rho :: "string \<Rightarrow> ('f lp_cut_symbol,string) lp_iterm" where eq: "lp_isubst (cut_tree a) sigma = lp_ieval (cut_term h) rho" by blast
  have round: "cut_tree \<circ> (cut_tree_back \<circ> u) = u" for u by (rule ext) simp
  have dec: "logic_subst (cut_tree_back \<circ> sigma) a = logic_eval (cut_tree_back \<circ> rho) h"
    by (subst cut_tree_injective[symmetric]) (simp add: cut_tree_eval cut_tree_subst cut_tree_embed lp_ieval_subst eq o_def)
  show "prolog_common_instance A a (logic_embed h)"
    by (rule prolog_rational_common_instance[OF ar br ra logic_embed_rational dec])
qed

lemma prolog_failed_head_step:
  fixes P :: "('f,string) logic_cut_program"
  assumes "prolog_failed_head A P s t"
  shows "(cut_state s,cut_state t) \<in> lpp_atomic_source (cut_program P) B U"
  using assms
proof (cases rule: prolog_failed_head.cases)
  case (backtrack c h us f ts gs m)
  let ?a = "LFun (LogicUser f) ts"
  let ?b = "SFun (LogicUser h) us"
  have no: "\<not> (\<exists>sigma rho :: string \<Rightarrow> ('f lp_cut_symbol,string) lp_iterm. lp_isubst (cut_tree ?a) sigma = lp_ieval (cut_term ?b) rho)"
    using backtrack prolog_common_instance_iff[where A=A and a="?a" and h="?b"] by blast
  have index: "c < length (cut_program P)" using backtrack by simp
  have native: "(cut_state s,cut_state t) \<in> lp_cut_mgu_source (cut_program P)"
    using lp_cut_mgu_source.backtrack[OF index, where a="cut_tree ?a" and gs="map cut_igoal gs" and m=m and es="cut_state t"]
      backtrack no by (simp add: cut_program_nth)
  with backtrack show ?thesis by (auto simp: lpp_builtin_active_def intro: lpp_atomic_source.base)
qed
theorem prolog_finite_triple_checked_query_with_head_failure:
  fixes args :: "(string logic_symbol,string) fo_term list" and SP :: "string lpp_success_clause list"
    and fallback :: "(string,nat list) lab"
  assumes "tp_spec I" "dpp_spec J"
    "check_lpp_established_finite_triples I J fuel (cut_program P) D Q T roots contexts blocks q modes chain_pred predicates constructors
      D' Q' outs fallback dnames pnames marks filters q' n positions labs proofs"
    "lpp_check_transfer_program T SP receipts"
    "logic_query (logic_symbol_arity A) (LogicUser q) modes (LAtom (LogicUser q) args)"
    and simulate: "\<And>s t. (s,t) \<in> other \<Longrightarrow>
      \<not> lpp_builtin_domain_bad lpp_builtin_signature lpp_finite_source_domain (cut_state s) \<Longrightarrow>
      (cut_state s,cut_state t) \<in> lpp_atomic_source (cut_program P) lpp_builtin_signature lpp_finite_source_builtin"
  shows "SN_on ({(s,t). prolog_branch_step ''2:;'' ''2:->'' s t \<or> logic_admin s = Some t} \<union>
    ({(s,t). prolog_defined_call lpp_builtin_signature P s t} \<union> ({(s,t). prolog_failed_head A P s t} \<union> other)))
    {[LogicGoals [LogicAtom (LAtom q (map logic_embed args))]]}"
  by (rule prolog_finite_triple_checked_query_with_calls[OF assms(1-5)]) (auto intro: prolog_failed_head_step simulate)

theorem prolog_scoped_mgu_resolve:
  fixes a :: "('f lp_cut_symbol,string) lp_iterm" and A :: "'f logic_symbol arity"
    and gs :: "('f lp_cut_symbol,string) lp_iterm lp_cut_goal list"
    and bs :: "('f lp_cut_symbol,string) term lp_cut_goal list"
    and E :: "('f lp_cut_symbol,string) term \<Rightarrow> ('f logic_symbol,string) logic_tree"
  defines "D \<equiv> \<lambda>t. logic_rational t \<and> logic_tree_arity_correct A t"
    and "C \<equiv> cut_tree_back ` set (concat (map lp_cut_terms gs))"
    and "E \<equiv> \<lambda>t. cut_tree_back (lp_ieval t LPIVar)"
    and "H \<equiv> E ` set (concat (map lp_cut_terms bs))"
  assumes left: "\<And>t. t \<in> insert (cut_tree_back a) C \<Longrightarrow> D t"
    and right: "\<And>t. t \<in> insert (E h) H \<Longrightarrow> D t"
    and match: "logic_subst s (cut_tree_back a) = logic_subst r (E h)"
    and general: "\<And>u v. logic_substitution_in D u \<Longrightarrow> logic_substitution_in D v \<Longrightarrow>
      logic_subst u (cut_tree_back a) = logic_subst v (E h) \<Longrightarrow> \<exists>k.
      (\<forall>t\<in>insert (cut_tree_back a) C. logic_subst k (logic_subst s t) = logic_subst u t) \<and>
      (\<forall>t\<in>insert (E h) H. logic_subst k (logic_subst r t) = logic_subst v t)"
  shows "lpc_mgu_resolve a gs h bs (cut_tree \<circ> s) (cut_tree \<circ> r)"
proof -
  have eval: "lp_isubst (cut_tree (E t)) z = lp_ieval t z" for t z
    by (simp add: E_def lp_ieval_subst)
  have matched: "lp_isubst a (cut_tree \<circ> s) = lp_ieval h (cut_tree \<circ> r)"
    using arg_cong[OF match, of cut_tree] by (simp only: cut_tree_subst eval cut_tree_native_roundtrip)
  show ?thesis unfolding lpc_mgu_resolve_def
  proof (intro conjI matched allI impI)
    fix u v :: "string \<Rightarrow> ('f lp_cut_symbol,string) lp_iterm"
    assume eq: "lp_isubst a u = lp_ieval h v"
    let ?u = "cut_tree_back \<circ> u" and ?v = "cut_tree_back \<circ> v"
    have round: "cut_tree \<circ> (cut_tree_back \<circ> z) = z" for z by (rule ext) simp
    have same: "logic_subst ?u (cut_tree_back a) = logic_subst ?v (E h)"
      by (subst cut_tree_injective[symmetric]) (simp only: cut_tree_subst eval cut_tree_native_roundtrip round eq)
    obtain k where caller: "\<forall>t\<in>insert (cut_tree_back a) C. logic_subst k (logic_subst s t) = logic_subst ?u t"
      and clause: "\<forall>t\<in>insert (E h) H. logic_subst k (logic_subst r t) = logic_subst ?v t"
    proof -
      have ex: "\<exists>k. (\<forall>t\<in>insert (cut_tree_back a) C. logic_subst k (logic_subst s t) = logic_subst ?u t) \<and>
        (\<forall>t\<in>insert (E h) H. logic_subst k (logic_subst r t) = logic_subst ?v t)"
        by (rule logic_rational_scoped_mgu_unrestricted[where A=A])
          (use left right general same in \<open>auto simp only: D_def C_def H_def finite_imageI finite_set\<close>)
      then show thesis using that by blast
    qed
    have l: "lp_isubst (lp_isubst t (cut_tree \<circ> s)) (cut_tree \<circ> k) = lp_isubst t u"
      if "cut_tree_back t \<in> insert (cut_tree_back a) C" for t
      using arg_cong[OF bspec[OF caller that], of cut_tree]
      by (simp only: cut_tree_subst cut_tree_native_roundtrip round)
    have rr: "lp_isubst (lp_ieval t (cut_tree \<circ> r)) (cut_tree \<circ> k) = lp_ieval t v"
      if "E t \<in> insert (E h) H" for t
      using arg_cong[OF bspec[OF clause that], of cut_tree]
      by (simp only: cut_tree_subst eval round)
    show "\<exists>k. lp_isubst (lp_isubst a (cut_tree \<circ> s)) k = lp_isubst a u \<and>
      map (lp_cut_map (\<lambda>t. lp_isubst (lp_isubst t (cut_tree \<circ> s)) k)) gs = map (lp_cut_map (\<lambda>t. lp_isubst t u)) gs \<and>
      map (lp_cut_map (\<lambda>t. lp_isubst (lp_ieval t (cut_tree \<circ> r)) k)) bs = map (lp_cut_map (\<lambda>t. lp_ieval t v)) bs"
      by (intro exI[of _ "cut_tree \<circ> k"] conjI; (rule l | intro map_cong refl lp_cut_goal_map_cong);
          (rule l | rule rr | simp); auto simp: C_def H_def)
  qed
qed

lemmas prolog_scoped_clause_transition = lp_cut_mgu_source.resolve[OF _ prolog_scoped_mgu_resolve]

lemma prolog_decode_call: "cut_tree_back (cut_atom a) = prolog_call_tree a"
  by (cases a) (simp add: cut_tree_back_simps map_map o_def)
lemma prolog_decode_embed: "cut_tree_back (lp_ieval (cut_term t) LPIVar) = logic_embed t"
  by (simp only: cut_tree_embed[symmetric] cut_tree_roundtrip)
lemma prolog_decode_head: "cut_tree_back (lp_ieval (cut_head h) LPIVar) = prolog_head_tree h"
  by (cases h) (simp add: cut_tree_back_simps map_map o_def prolog_decode_embed)

lemma prolog_pending_decode:
  "cut_tree_back ` set (concat (map lp_cut_terms (map cut_igoal gs))) = prolog_pending_terms gs"
proof -
  have one: "map cut_tree_back (lp_cut_terms (cut_igoal g)) = prolog_match_terms prolog_call_tree id g" for g
    by (cases g) (simp_all add: cut_tree_back_simps map_map o_def)
  note terms = arg_cong[OF one, where f=set, unfolded set_map]
  show ?thesis by (induct gs) (simp_all only: list.map concat.simps set_append list.set image_Un image_empty terms Un_empty_left)
qed

lemma prolog_body_decode:
  "(\<lambda>t. cut_tree_back (lp_ieval t LPIVar)) ` set (concat (map lp_cut_terms (map cut_fgoal bs))) = prolog_body_terms bs"
proof -
  have one: "map (\<lambda>t. cut_tree_back (lp_ieval t LPIVar)) (lp_cut_terms (cut_fgoal g)) =
    prolog_match_terms prolog_head_tree logic_embed g" for g
    by (cases g) (simp_all add: cut_tree_back_simps map_map o_def prolog_decode_embed)
  note terms = arg_cong[OF one, where f=set, unfolded set_map]
  show ?thesis by (induct bs) (simp_all only: list.map concat.simps set_append list.set image_Un image_empty terms Un_empty_left)
qed

lemma prolog_unification_factor:
  fixes a :: "('f logic_symbol,string) logic_tree"
  assumes valid: "\<forall>t\<in>insert a (insert b C). prolog_match_domain A t" and fin: "finite C"
    and mgu: "logic_mgu (prolog_match_domain A) (LAtom () [a]) (LAtom () [b]) s"
    and eq: "logic_subst u a = logic_subst u b"
  shows "\<exists>k. \<forall>t\<in>insert a (insert b C). logic_subst k (logic_subst s t) = logic_subst u t"
proof -
  let ?T = "insert a (insert b C)"
  let ?O = "image (Pair u) ?T"
  have wf: "prolog_match_domain A t" if "(w,t) \<in> ?O" for w t using that valid by auto
  have finite: "finite ?O" using fin by simp
  obtain p restore where dom: "\<forall>x. prolog_match_domain A (p x)"
    and factor: "\<forall>(w,t)\<in>?O. p (logic_subst w t) = logic_subst (p \<circ> w) t \<and>
      logic_subst restore (p (logic_subst w t)) = logic_subst w t"
  proof -
    have "\<exists>p restore. (\<forall>x. prolog_match_domain A (p x)) \<and>
      (\<forall>(w,t)\<in>?O. p (logic_subst w t) = logic_subst (p \<circ> w) t \<and>
        logic_subst restore (p (logic_subst w t)) = logic_subst w t)"
      by (rule logic_rational_instance_factorization[OF finite]) (erule wf)
    then show thesis using that by blast
  qed
  have pair: "p (logic_subst u t) = logic_subst (p \<circ> u) t \<and>
    logic_subst restore (p (logic_subst u t)) = logic_subst u t" if "t \<in> ?T" for t
    using bspec[OF factor, of "(u,t)"] that by auto
  have da: "logic_substitution_in (prolog_match_domain A) (p \<circ> u)"
    using dom by (simp add: logic_substitution_in_def)
  have same: "logic_subst (p \<circ> u) a = logic_subst (p \<circ> u) b"
    using pair[OF insertI1] pair[OF insertI2[OF insertI1]] eq by metis
  obtain v where vars: "\<forall>x. (p \<circ> u) x = logic_subst v (s x)"
    using mgu da same unfolding logic_mgu_def by fastforce
  have v: "(\<lambda>x. logic_subst v (s x)) = p \<circ> u" by (rule ext) (metis vars)
  show ?thesis
  proof (intro exI[of _ "\<lambda>x. logic_subst restore (v x)"] ballI)
    fix t assume mem: "t \<in> ?T"
    show "logic_subst (\<lambda>x. logic_subst restore (v x)) (logic_subst s t) = logic_subst u t"
      by (simp only: logic_subst_composition[symmetric, of restore v]
        logic_subst_composition[of v s] v pair[OF mem, THEN conjunct1, symmetric] pair[OF mem, THEN conjunct2])
  qed
qed

lemma prolog_standalone_unification_success:
  fixes A :: "'f arity" and P :: "('f,string) lp_cut_program"
  assumes "prolog_unification_success A x y"
  shows "(cut_state x,cut_state y) \<in> lpp_atomic_source P B U"
  using assms
proof (cases rule: prolog_unification_success.cases)
  case (unify a b gs s es)
  let ?C = "prolog_pending_terms gs"
  let ?gs = "map cut_igoal gs"
  have eq: "logic_subst s a = logic_subst s b" using unify unfolding logic_mgu_def by simp
  have matched: "lp_isubst (cut_tree a) (cut_tree \<circ> s) = lp_isubst (cut_tree b) (cut_tree \<circ> s)"
    using arg_cong[OF eq, of cut_tree] by (simp only: cut_tree_subst)
  have native: "lpc_mgu_unify (cut_tree a) (cut_tree b) ?gs (cut_tree \<circ> s)"
    unfolding lpc_mgu_unify_def
  proof (intro conjI matched allI impI)
    fix u :: "string \<Rightarrow> ('f lp_cut_symbol,string) lp_iterm"
    assume same: "lp_isubst (cut_tree a) u = lp_isubst (cut_tree b) u"
    let ?u = "cut_tree_back \<circ> u"
    have round: "cut_tree \<circ> ?u = u" by (rule ext) simp
    have public: "logic_subst ?u a = logic_subst ?u b"
      by (subst cut_tree_injective[symmetric]) (simp only: cut_tree_subst round same)
    obtain k where factor: "\<forall>t\<in>insert a (insert b ?C). logic_subst k (logic_subst s t) = logic_subst ?u t"
      using prolog_unification_factor[OF unify(3) finite_set unify(4) public] by blast
    have selected: "lp_isubst (lp_isubst (cut_tree a) (cut_tree \<circ> s)) (cut_tree \<circ> k) = lp_isubst (cut_tree a) u"
      using arg_cong[OF bspec[OF factor insertI1], of cut_tree] by (simp only: cut_tree_subst round)
    have pending: "lp_isubst (lp_isubst t (cut_tree \<circ> s)) (cut_tree \<circ> k) = lp_isubst t u"
      if "t \<in> set (concat (map lp_cut_terms ?gs))" for t
    proof -
      have "cut_tree_back t \<in> ?C" using that prolog_pending_decode[of gs] by blast
      then have mem: "cut_tree_back t \<in> insert a (insert b ?C)" by simp
      from arg_cong[OF bspec[OF factor mem], of cut_tree] show ?thesis
        by (simp only: cut_tree_subst round cut_tree_native_roundtrip)
    qed
    show "\<exists>d. lp_isubst (lp_isubst (cut_tree a) (cut_tree \<circ> s)) d = lp_isubst (cut_tree a) u \<and>
      map (lp_cut_map (\<lambda>t. lp_isubst (lp_isubst t (cut_tree \<circ> s)) d)) ?gs = map (lp_cut_map (\<lambda>t. lp_isubst t u)) ?gs"
      by (intro exI[of _ "cut_tree \<circ> k"] conjI selected map_cong refl lp_cut_goal_map_cong)
        (rule pending; force)
  qed
  have edge: "(cut_state x,cut_state y) \<in> lp_cut_mgu_source P"
    using unify lp_cut_mgu_source.unify[OF native, where es="cut_state es" and P=P]
    by (simp add: cut_goal_subst map_map o_def)
  with unify show ?thesis by (auto simp: lpp_builtin_active_def intro: lpp_atomic_source.base)
qed

theorem prolog_successful_head_step:
  fixes P :: "('f,string) logic_cut_program"
  assumes "prolog_successful_head A P x y"
  shows "(cut_state x,cut_state y) \<in> lpp_atomic_source (cut_program P) B U"
  using assms
proof (cases rule: prolog_successful_head.cases)
  case (resolve c h bs a gs s r m es)
  have idx: "c < length (cut_program P)" using resolve by simp
  have nth: "cut_program P!c = (cut_head h,map cut_fgoal bs)" using resolve by (simp add: cut_program_nth)
  have mgu: "lpc_mgu_resolve (cut_atom a) (map cut_igoal gs) (cut_head h) (map cut_fgoal bs)
    (cut_tree \<circ> s) (cut_tree \<circ> r)"
    apply (rule prolog_scoped_mgu_resolve[where A="logic_symbol_arity A"])
    unfolding prolog_decode_call prolog_decode_head prolog_pending_decode prolog_body_decode
    using resolve(5,6) unfolding prolog_scoped_match_def by blast+
  note native = lp_cut_mgu_source.resolve[OF idx, where a="cut_atom a" and gs="map cut_igoal gs"
    and m=m and es="cut_state es" and \<sigma>="cut_tree \<circ> s" and \<rho>="cut_tree \<circ> r"]
  have edge: "(cut_state x,cut_state y) \<in> lp_cut_mgu_source (cut_program P)"
    using native mgu resolve by (cases a) (simp add: nth cut_goal_eval_bind cut_goal_subst map_map o_def)
  with resolve show ?thesis by (auto simp: lpp_builtin_active_def intro: lpp_atomic_source.base)
qed

theorem prolog_finite_triple_checked_query_with_head_matching:
  fixes args :: "(string logic_symbol,string) fo_term list" and SP :: "string lpp_success_clause list"
    and fallback :: "(string,nat list) lab"
  assumes "tp_spec I" "dpp_spec J"
    "check_lpp_established_finite_triples I J fuel (cut_program P) D Q T roots contexts blocks q modes chain_pred predicates constructors
      D' Q' outs fallback dnames pnames marks filters q' n positions labs proofs"
    "lpp_check_transfer_program T SP receipts"
    "logic_query (logic_symbol_arity A) (LogicUser q) modes (LAtom (LogicUser q) args)"
    and simulate: "\<And>s t. (s,t) \<in> other \<Longrightarrow>
      \<not> lpp_builtin_domain_bad lpp_builtin_signature lpp_finite_source_domain (cut_state s) \<Longrightarrow>
      (cut_state s,cut_state t) \<in> lpp_atomic_source (cut_program P) lpp_builtin_signature lpp_finite_source_builtin"
  shows "SN_on ({(s,t). prolog_branch_step ''2:;'' ''2:->'' s t \<or> logic_admin s = Some t} \<union>
    ({(s,t). prolog_defined_call lpp_builtin_signature P s t} \<union> ({(s,t). prolog_failed_head A P s t} \<union> ({(s,t). prolog_successful_head A P s t} \<union> other))))
    {[LogicGoals [LogicAtom (LAtom q (map logic_embed args))]]}"
  by (rule prolog_finite_triple_checked_query_with_head_failure[OF assms(1-5)]) (auto intro: prolog_successful_head_step simulate)

theorem prolog_finite_triple_checked_query_with_undefined_calls:
  fixes args :: "(string logic_symbol,string) fo_term list" and SP :: "string lpp_success_clause list"
    and fallback :: "(string,nat list) lab"
  assumes "tp_spec I" "dpp_spec J"
    "check_lpp_established_finite_triples I J fuel (cut_program P) D Q T roots contexts blocks q modes chain_pred predicates constructors
      D' Q' outs fallback dnames pnames marks filters q' n positions labs proofs"
    "lpp_check_transfer_program T SP receipts"
    "logic_query (logic_symbol_arity A) (LogicUser q) modes (LAtom (LogicUser q) args)"
    and simulate: "\<And>s t. (s,t) \<in> other \<Longrightarrow>
      \<not> lpp_builtin_domain_bad lpp_builtin_signature lpp_finite_source_domain (cut_state s) \<Longrightarrow>
      (cut_state s,cut_state t) \<in> lpp_atomic_source (cut_program P) lpp_builtin_signature lpp_finite_source_builtin"
  shows "SN_on (({(s,t). prolog_branch_step ''2:;'' ''2:->'' s t \<or> logic_admin s = Some t} \<union>
    ({(s,t). prolog_defined_call lpp_builtin_signature P s t} \<union> ({(s,t). prolog_failed_head A P s t} \<union> ({(s,t). prolog_successful_head A P s t} \<union> other)))) \<union> {(s,t). prolog_undefined_call lpp_builtin_signature P s t})
    {[LogicGoals [LogicAtom (LAtom q (map logic_embed args))]]}"
proof -
  let ?R = "{(s,t). prolog_branch_step ''2:;'' ''2:->'' s t \<or> logic_admin s = Some t} \<union>
    ({(s,t). prolog_defined_call lpp_builtin_signature P s t} \<union> ({(s,t). prolog_failed_head A P s t} \<union>
    ({(s,t). prolog_successful_head A P s t} \<union> other)))"
  have no_other: "([],t) \<notin> other" for t
    using simulate[of "[]" t] by (auto simp: lpp_atomic_source_empty)
  have empty: "\<And>t. ([],t) \<notin> ?R"
    by (auto simp: no_other elim: prolog_branch_step.cases prolog_defined_call.cases
      prolog_failed_head.cases prolog_successful_head.cases)
  have stops: "lp_prolog_stop_extension ?R (\<lambda>s. prolog_undefined_call lpp_builtin_signature P s []) =
      ?R \<union> {(s,t). prolog_undefined_call lpp_builtin_signature P s t}"
    unfolding lp_prolog_stop_extension_def by (auto elim: prolog_undefined_call.cases intro: prolog_undefined_call.abort)
  have sn: "SN_on (lp_prolog_stop_extension ?R (\<lambda>s. prolog_undefined_call lpp_builtin_signature P s []))
      {[LogicGoals [LogicAtom (LAtom q (map logic_embed args))]]}"
    by (rule lp_prolog_stop_extension_SN[OF _ empty],
        rule prolog_finite_triple_checked_query_with_head_matching[OF assms])
  show ?thesis using sn by (simp only: stops)
qed

end
