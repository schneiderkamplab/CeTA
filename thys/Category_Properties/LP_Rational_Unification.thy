theory LP_Rational_Unification
  imports LP_Domain_Properties
begin

primcorec logic_finite_projection where
  "logic_finite_projection N z t = (case t of LVar x \<Rightarrow> LVar z |
    LFun f ts \<Rightarrow> if t \<in> N then LFun f (map (logic_finite_projection N z) ts) else LVar z)"

lemma logic_finite_projection_simps [simp]:
  "logic_finite_projection N z (LVar x) = LVar z"
  "logic_finite_projection N z (LFun f ts) = (if LFun f ts \<in> N then
    LFun f (map (logic_finite_projection N z) ts) else LVar z)"
  by (subst logic_finite_projection.code; simp)+

lemma logic_finite_projection_cover:
  "logic_subtree u (logic_finite_projection N z t) \<Longrightarrow>
    u \<in> insert (LVar z) (logic_finite_projection N z ` N)"
proof (induct u "logic_finite_projection N z t" arbitrary: t rule: logic_subtree.induct)
  case root
  show ?case
  proof (cases "t \<in> N")
    case True then show ?thesis by blast
  next
    case False
    then have "logic_finite_projection N z t = LVar z" by (cases t) auto
    then show ?thesis by simp
  qed
next
  case (child u ts v f)
  then obtain g ws where shape: "t = LFun g ws" "t \<in> N"
    by (cases t) (auto split: if_splits)
  obtain w where "u = logic_finite_projection N z w"
    using child shape by auto
  then show ?case using child.hyps(3) by blast
qed

lemma logic_finite_projection_rational:
  "finite N \<Longrightarrow> logic_rational (logic_finite_projection N z t)"
  unfolding logic_rational_def
  by (rule finite_subset[of _ "insert (LVar z) (logic_finite_projection N z ` N)"])
    (auto dest: logic_finite_projection_cover)

lemma logic_finite_projection_subst:
  assumes covered: "\<forall>u. logic_subtree u t \<longrightarrow> logic_subst s u \<in> N"
  shows "logic_finite_projection N z (logic_subst s t) =
    logic_subst (logic_finite_projection N z \<circ> s) t"
  using covered
  by (coinduction arbitrary: t rule: logic_tree.coinduct_strong)
    (case_tac t; auto simp: list_all2_map1 list_all2_map2 list_all2_same
      intro: logic_subtree.root logic_subtree.child)

theorem logic_rational_unifier_exists:
  assumes "logic_rational a" "logic_rational b" "logic_subst s a = logic_subst s b"
  shows "\<exists>r. logic_substitution_in logic_rational r \<and> logic_subst r a = logic_subst r b"
proof -
  let ?N = "logic_subst s ` ({u. logic_subtree u a} \<union> {u. logic_subtree u b})"
  let ?P = "logic_finite_projection ?N undefined"
  have fin: "finite ?N" using assms by (simp add: logic_rational_def)
  have pa: "?P (logic_subst s a) = logic_subst (?P \<circ> s) a"
    by (rule logic_finite_projection_subst) auto
  have pb: "?P (logic_subst s b) = logic_subst (?P \<circ> s) b"
    by (rule logic_finite_projection_subst) auto
  show ?thesis using pa pb assms(3)
    by (intro exI[of _ "?P \<circ> s"]) (auto simp: logic_substitution_in_def logic_finite_projection_rational[OF fin])
qed

end
