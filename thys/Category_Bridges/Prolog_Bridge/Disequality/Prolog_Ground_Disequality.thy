theory Prolog_Ground_Disequality
  imports "Category_Specifications.Prolog_Disequality_Spec"
    "Category_LP_Bridge.LP_Cut_Ranked_Representation"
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

end
