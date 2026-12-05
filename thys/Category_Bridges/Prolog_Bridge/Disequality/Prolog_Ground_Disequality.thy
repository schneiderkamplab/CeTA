theory Prolog_Ground_Disequality
  imports "Category_Specifications.Prolog_Disequality_Spec"
    "Category_Properties.LP_Rational_Unification"
    "Category_LP_Bridge.LP_Cut_Ranked_MGU"
    "Category_LP_Library.LP_Prolog_Ground_Disequality"
begin

lemma prolog_native_unifier_of_public:
  fixes a b :: "(('f \<times> nat) logic_symbol,'v) logic_tree"
  assumes "prolog_unifiable snd a b"
  shows "\<exists>s :: 'v \<Rightarrow> ('f lp_cut_symbol,'v) lp_iterm.
    lp_isubst (cut_tree (cut_unrank_tree a)) s = lp_isubst (cut_tree (cut_unrank_tree b)) s"
proof -
  obtain s where eq: "logic_subst s a = logic_subst s b"
    using assms unfolding prolog_unifiable_def by blast
  have "cut_tree (cut_unrank_tree (logic_subst s a)) = cut_tree (cut_unrank_tree (logic_subst s b))"
    using eq by simp
  then show ?thesis by (auto simp only: cut_unrank_subst cut_tree_subst)
qed

lemma prolog_public_unifier_of_native_rational:
  fixes a b :: "(('f \<times> nat) logic_symbol,'v) logic_tree"
    and s :: "'v \<Rightarrow> ('f lp_cut_symbol,'v) lp_iterm"
  assumes ar: "logic_tree_arity_correct (logic_symbol_arity snd) a"
    and br: "logic_tree_arity_correct (logic_symbol_arity snd) b"
    and images: "\<And>x. logic_rational (cut_tree_back (s x))"
    and solution: "lp_isubst (cut_tree (cut_unrank_tree a)) s = lp_isubst (cut_tree (cut_unrank_tree b)) s"
  shows "prolog_unifiable snd a b"
proof -
  let ?u = "cut_tree_back \<circ> s"
  have inv: "cut_tree \<circ> ?u = s" by (rule ext) simp
  have eq: "logic_subst ?u (cut_unrank_tree a) = logic_subst ?u (cut_unrank_tree b)"
    using solution by (subst cut_tree_injective[symmetric]) (simp only: cut_tree_subst inv)
  have ranked: "logic_subst (cut_rank_tree \<circ> ?u) a = logic_subst (cut_rank_tree \<circ> ?u) b"
    using arg_cong[OF eq, where f=cut_rank_tree]
    by (simp only: cut_rank_subst cut_rank_unrank_tree[OF ar] cut_rank_unrank_tree[OF br])
  have domain: "logic_substitution_in logic_rational (cut_rank_tree \<circ> ?u)"
    using images by (simp add: logic_substitution_in_def cut_rank_rational)
  show ?thesis unfolding prolog_unifiable_def
    using logic_arity_unifiable_iff[where D=logic_rational and z=undefined, OF ar br logic_arity_project_rational]
      domain ranked by blast
qed

lemma prolog_native_ground_unifiable:
  fixes a b :: "(('f \<times> nat) logic_symbol,'v) logic_tree"
  assumes ar: "logic_tree_arity_correct (logic_symbol_arity snd) a"
    and br: "logic_tree_arity_correct (logic_symbol_arity snd) b"
    and ag: "lp_seg_ground (cut_tree (cut_unrank_tree a))"
    and bg: "lp_seg_ground (cut_tree (cut_unrank_tree b))"
  shows "prolog_unifiable snd a b \<longleftrightarrow>
    (\<exists>s :: 'v \<Rightarrow> ('f lp_cut_symbol,'v) lp_iterm. lp_isubst (cut_tree (cut_unrank_tree a)) s = lp_isubst (cut_tree (cut_unrank_tree b)) s)"
proof -
  let ?E = "\<lambda>t. cut_tree (cut_unrank_tree t)"
  have iff: "prolog_unifiable snd a b \<longleftrightarrow> ?E a = ?E b"
  proof
    assume "prolog_unifiable snd a b"
    then obtain s where eq: "logic_subst s a = logic_subst s b"
      unfolding prolog_unifiable_def by blast
    have "?E (logic_subst s a) = ?E (logic_subst s b)" using eq by simp
    then show "?E a = ?E b"
      by (simp only: cut_unrank_subst cut_tree_subst lp_seg_ground_subst[OF ag] lp_seg_ground_subst[OF bg])
  next
    assume "?E a = ?E b"
    then have "cut_unrank_tree a = cut_unrank_tree b" by simp
    then have "a = b" using cut_rank_unrank_tree[OF ar] cut_rank_unrank_tree[OF br] by metis
    then show "prolog_unifiable snd a b"
      unfolding prolog_unifiable_def by (intro exI[of _ LVar]) (simp add: logic_substitution_in_def)
  qed
  show ?thesis using iff by (simp add: lp_seg_ground_subst[OF ag] lp_seg_ground_subst[OF bg])
qed

corollary prolog_native_ground_outcome:
  assumes "logic_tree_arity_correct (logic_symbol_arity snd) a"
    "logic_tree_arity_correct (logic_symbol_arity snd) b"
    "lp_seg_ground (cut_tree (cut_unrank_tree a))"
    "lp_seg_ground (cut_tree (cut_unrank_tree b))"
  shows "lpp_rational_disequality_outcome (cut_tree (cut_unrank_tree a))
    (cut_tree (cut_unrank_tree b)) outcome \<longleftrightarrow>
    outcome = (if prolog_unifiable snd a b then LPPBuiltinFailure else LPPBuiltinSuccess LPIVar)"
  unfolding lpp_rational_disequality_outcome_def
  by (simp only: prolog_native_ground_unifiable[OF assms])

theorem prolog_native_rational_unifiable:
  fixes a b :: "(('f \<times> nat) logic_symbol,'v) logic_tree"
  assumes ar: "logic_tree_arity_correct (logic_symbol_arity snd) a"
    and br: "logic_tree_arity_correct (logic_symbol_arity snd) b"
    and ra: "logic_rational a" and rb: "logic_rational b"
  shows "prolog_unifiable snd a b \<longleftrightarrow> (\<exists>s :: 'v \<Rightarrow> ('f lp_cut_symbol,'v) lp_iterm.
    lp_isubst (cut_tree (cut_unrank_tree a)) s = lp_isubst (cut_tree (cut_unrank_tree b)) s)"
proof
  assume "prolog_unifiable snd a b"
  then show "\<exists>s :: 'v \<Rightarrow> ('f lp_cut_symbol,'v) lp_iterm.
    lp_isubst (cut_tree (cut_unrank_tree a)) s = lp_isubst (cut_tree (cut_unrank_tree b)) s"
    by (rule prolog_native_unifier_of_public)
next
  assume "\<exists>s :: 'v \<Rightarrow> ('f lp_cut_symbol,'v) lp_iterm.
    lp_isubst (cut_tree (cut_unrank_tree a)) s = lp_isubst (cut_tree (cut_unrank_tree b)) s"
  then obtain s :: "'v \<Rightarrow> ('f lp_cut_symbol,'v) lp_iterm" where eq:
    "lp_isubst (cut_tree (cut_unrank_tree a)) s = lp_isubst (cut_tree (cut_unrank_tree b)) s" by blast
  have inv: "cut_tree \<circ> (cut_tree_back \<circ> s) = s" by (rule ext) simp
  have dec: "logic_subst (cut_tree_back \<circ> s) (cut_unrank_tree a) =
      logic_subst (cut_tree_back \<circ> s) (cut_unrank_tree b)"
    using eq by (subst cut_tree_injective[symmetric]) (simp only: cut_tree_subst inv)
  obtain r where dom: "logic_substitution_in logic_rational r"
    and sol: "logic_subst r (cut_unrank_tree a) = logic_subst r (cut_unrank_tree b)"
    using logic_rational_unifier_exists[OF cut_unrank_rational[OF ra] cut_unrank_rational[OF rb] dec] by blast
  show "prolog_unifiable snd a b"
    by (rule prolog_public_unifier_of_native_rational[where s="cut_tree \<circ> r", OF ar br])
      (use dom arg_cong[OF sol, where f=cut_tree] in \<open>auto simp: logic_substitution_in_def cut_tree_subst\<close>)
qed

corollary prolog_native_rational_outcome:
  assumes "logic_tree_arity_correct (logic_symbol_arity snd) a"
    "logic_tree_arity_correct (logic_symbol_arity snd) b" "logic_rational a" "logic_rational b"
  shows "lpp_rational_disequality_outcome (cut_tree (cut_unrank_tree a))
    (cut_tree (cut_unrank_tree b)) outcome \<longleftrightarrow>
    outcome = (if prolog_unifiable snd a b then LPPBuiltinFailure else LPPBuiltinSuccess LPIVar)"
  unfolding lpp_rational_disequality_outcome_def
  by (simp only: prolog_native_rational_unifiable[OF assms])

ML \<open>
val results = @{thms logic_rational_unifier_exists prolog_native_rational_outcome};
val _ = if Thm_Deps.has_skip_proof results orelse not (null (Thm_Deps.all_oracles results))
  then error "Unexpected rational disequality proof dependency" else ();
\<close>

end
