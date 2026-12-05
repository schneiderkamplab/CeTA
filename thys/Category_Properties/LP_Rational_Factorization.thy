theory LP_Rational_Factorization
  imports LP_Rational_Unification LP_Arity_Projection
begin

primcorec logic_tag_projection where
  "logic_tag_projection A N tag t = (case t of LVar x \<Rightarrow> LVar (tag t) |
    LFun f ts \<Rightarrow> if t \<in> N \<and> length ts = A f then
      LFun f (map (logic_tag_projection A N tag) ts) else LVar (tag t))"

lemma logic_tag_projection_simps [simp]:
  "logic_tag_projection A N tag (LVar x) = LVar (tag (LVar x))"
  "logic_tag_projection A N tag (LFun f ts) =
    (if LFun f ts \<in> N \<and> length ts = A f then
      LFun f (map (logic_tag_projection A N tag) ts) else LVar (tag (LFun f ts)))"
  by (subst logic_tag_projection.code; simp)+

lemma logic_tag_projection_correct:
  "logic_tree_arity_correct A (logic_tag_projection A N tag t)"
  by (coinduction arbitrary: t) (case_tac t; auto simp: list_all_iff)

lemma logic_tag_projection_subst:
  assumes "logic_tree_arity_correct A t"
    "\<forall>u. logic_subtree u t \<longrightarrow> logic_subst s u \<in> N"
  shows "logic_tag_projection A N tag (logic_subst s t) =
    logic_subst (logic_tag_projection A N tag \<circ> s) t"
  using assms
  by (coinduction arbitrary: t rule: logic_tree.coinduct_strong)
    (case_tac t; auto simp: list_all_iff list_all2_map1 list_all2_map2 list_all2_same
      intro: logic_subtree.root logic_subtree.child)

lemma logic_tag_projection_restore:
  assumes "t \<in> B" and inverse: "\<And>u. u \<in> B \<Longrightarrow> restore (tag u) = u"
    and children: "\<And>f ts u. LFun f ts \<in> N \<Longrightarrow> u \<in> set ts \<Longrightarrow> u \<in> B"
  shows "logic_subst restore (logic_tag_projection A N tag t) = t"
  using assms(1)
  by (coinduction arbitrary: t rule: logic_tree.coinduct_strong)
    (case_tac t; auto simp: inverse list_all2_map1 list_all2_same split: if_splits
      intro: children)

lemma logic_tag_projection_cover:
  "logic_subtree u (logic_tag_projection A N tag t) \<Longrightarrow>
    u \<in> LVar ` range tag \<union> logic_tag_projection A N tag ` N"
proof (induct u "logic_tag_projection A N tag t" arbitrary: t rule: logic_subtree.induct)
  case root
  show ?case
  proof (cases "t \<in> N")
    case True then show ?thesis by blast
  next
    case False then have "logic_tag_projection A N tag t = LVar (tag t)" by (cases t) auto
    then show ?thesis by blast
  qed
next
  case (child u ts v f)
  then obtain g ws where shape: "t = LFun g ws" "t \<in> N" "length ws = A g"
    by (cases t) (auto split: if_splits)
  obtain w where "u = logic_tag_projection A N tag w" using child shape by auto
  then show ?case using child.hyps(3) by blast
qed

lemma logic_tag_projection_rational:
  assumes "finite N" "finite (range tag)"
  shows "logic_rational (logic_tag_projection A N tag t)"
  unfolding logic_rational_def
  by (rule finite_subset[of _ "LVar ` range tag \<union> logic_tag_projection A N tag ` N"])
    (use logic_tag_projection_cover[where A=A and N=N and tag=tag and t=t] assms in auto)

lemma logic_finite_string_tags:
  fixes B :: "'a set"
  assumes "finite B"
  obtains tag :: "'a \<Rightarrow> string" and restore where "finite (range tag)"
    "\<And>t. t \<in> B \<Longrightarrow> restore (tag t) = t"
proof -
  obtain xs where xs: "set xs = B" using finite_list[OF assms] by blast
  have "\<exists>i. i < length xs \<and> xs ! i = t" if "t \<in> B" for t
    using that by (simp only: xs[symmetric] in_set_conv_nth)
  then have ex: "\<And>t. t \<in> B \<Longrightarrow> \<exists>i. xs ! i = t" by blast
  let ?idx = "\<lambda>t. SOME i. xs ! i = t"
  have idx: "\<And>t. t \<in> B \<Longrightarrow> xs ! ?idx t = t" by (rule someI_ex[OF ex])
  let ?tag = "\<lambda>t. if t \<in> B then replicate (?idx t) (CHR ''x'') else []"
  have "range ?tag \<subseteq> insert [] (?tag ` B)" by auto
  then have fin: "finite (range ?tag)" by (rule finite_subset) (simp add: assms)
  show thesis by (rule that[of ?tag "\<lambda>s. xs ! length s", OF fin]) (simp add: idx)
qed

theorem logic_rational_instance_factorization:
  fixes observations :: "((string \<Rightarrow> ('f,string) logic_tree) \<times> ('f,string) logic_tree) set"
  assumes fin: "finite observations"
    and inputs: "\<And>s t. (s,t) \<in> observations \<Longrightarrow> logic_rational t \<and> logic_tree_arity_correct A t"
  shows "\<exists>(p :: ('f,string) logic_tree \<Rightarrow> ('f,string) logic_tree) restore.
    (\<forall>x. logic_rational (p x) \<and> logic_tree_arity_correct A (p x)) \<and>
    (\<forall>(s,t)\<in>observations. p (logic_subst s t) = logic_subst (p \<circ> s) t \<and>
      logic_subst restore (p (logic_subst s t)) = logic_subst s t)"
proof -
  let ?nodes = "\<lambda>(s,t). logic_subst s ` {u. logic_subtree u t}"
  let ?N = "\<Union>(?nodes ` observations)"
  have nf: "finite ?N" using fin inputs
    by (auto intro!: finite_UN_I simp: case_prod_beta logic_rational_def)
  let ?children = "\<lambda>t. case t of LVar x \<Rightarrow> {} | LFun f ts \<Rightarrow> set ts"
  let ?B = "?N \<union> (\<Union>t\<in>?N. ?children t)"
  have cf: "finite (?children t)" for t by (cases t) auto
  have bf: "finite ?B" by (intro finite_UnI nf finite_UN_I cf)
  obtain tag :: "('f,string) logic_tree \<Rightarrow> string" and restore where
    tf: "finite (range tag)" and inv: "\<And>t. t \<in> ?B \<Longrightarrow> restore (tag t) = t"
    proof (rule logic_finite_string_tags[OF bf])
    fix tag :: "('f,string) logic_tree \<Rightarrow> string" and restore
    assume "finite (range tag)" "\<And>t. t \<in> ?B \<Longrightarrow> restore (tag t) = t"
    then show thesis by (rule that)
  qed
  let ?p = "logic_tag_projection A ?N tag"
  have covered: "logic_subst s u \<in> ?N" if "(s,t) \<in> observations" "logic_subtree u t" for s t u
    using that by (force simp: case_prod_beta)
  have project: "?p (logic_subst s t) = logic_subst (?p \<circ> s) t" if "(s,t) \<in> observations" for s t
    by (rule logic_tag_projection_subst) (use covered that inputs in auto)
  have recover: "logic_subst restore (?p (logic_subst s t)) = logic_subst s t"
    if "(s,t) \<in> observations" for s t
    proof (rule logic_tag_projection_restore[where B="?B", OF _ inv])
    show "logic_subst s t \<in> ?B" by (rule UnI1, rule covered[OF that logic_subtree.root])
  next
    fix f ts u assume n: "LFun f ts \<in> ?N" and child: "u \<in> set ts"
    show "u \<in> ?B" by (rule UnI2, rule UN_I[OF n]) (simp add: child)
  qed
  show ?thesis by (intro exI[of _ ?p] exI[of _ restore])
    (auto intro: logic_tag_projection_correct logic_tag_projection_rational[OF nf tf] project recover)
qed

text \<open>The caller and the clause use separate variable scopes. A single
factor must account for both scopes, including terms that survive resolution.\<close>
theorem logic_rational_scoped_mgu_unrestricted:
  fixes a :: "('f,string) logic_tree" and A :: "'f arity"
  defines "D \<equiv> \<lambda>t. logic_rational t \<and> logic_tree_arity_correct A t"
  assumes left: "\<And>t. t \<in> insert a C \<Longrightarrow> D t"
    and right: "\<And>t. t \<in> insert b H \<Longrightarrow> D t"
    and finite: "finite C" "finite H"
    and general: "\<And>u v. logic_substitution_in D u \<Longrightarrow> logic_substitution_in D v \<Longrightarrow>
      logic_subst u a = logic_subst v b \<Longrightarrow> \<exists>k.
      (\<forall>t\<in>insert a C. logic_subst k (logic_subst s t) = logic_subst u t) \<and>
      (\<forall>t\<in>insert b H. logic_subst k (logic_subst r t) = logic_subst v t)"
    and eq: "logic_subst u a = logic_subst v b"
  shows "\<exists>k. (\<forall>t\<in>insert a C. logic_subst k (logic_subst s t) = logic_subst u t) \<and>
    (\<forall>t\<in>insert b H. logic_subst k (logic_subst r t) = logic_subst v t)"
proof -
  let ?L = "insert a C" and ?R = "insert b H"
  let ?O = "Pair u ` ?L \<union> Pair v ` ?R"
  have fin: "finite ?O" using finite by simp
  have wf: "logic_rational t \<and> logic_tree_arity_correct A t" if "(w,t) \<in> ?O" for w t
    using that left right unfolding D_def by auto
  obtain p restore where dom: "\<forall>x. logic_rational (p x) \<and> logic_tree_arity_correct A (p x)"
    and factor: "\<forall>(w,t)\<in>?O. p (logic_subst w t) = logic_subst (p \<circ> w) t \<and>
      logic_subst restore (p (logic_subst w t)) = logic_subst w t"
  proof -
    have ex: "\<exists>p restore. (\<forall>x. logic_rational (p x) \<and> logic_tree_arity_correct A (p x)) \<and>
      (\<forall>(w,t)\<in>?O. p (logic_subst w t) = logic_subst (p \<circ> w) t \<and>
      logic_subst restore (p (logic_subst w t)) = logic_subst w t)"
      by (rule logic_rational_instance_factorization[OF fin]) (erule wf)
    from ex show thesis using that by blast
  qed
  have pair: "p (logic_subst w t) = logic_subst (p \<circ> w) t \<and>
    logic_subst restore (p (logic_subst w t)) = logic_subst w t"
    if "(w,t) \<in> ?O" for w t
    by (rule bspec[OF factor that, unfolded case_prod_conv])
  note projected = pair[THEN conjunct1] and restored = pair[THEN conjunct2]
  have d: "logic_substitution_in D (p \<circ> w)" for w
    using dom by (simp add: logic_substitution_in_def D_def)
  have ul: "(u,a) \<in> ?O" and vr: "(v,b) \<in> ?O" by auto
  have same: "logic_subst (p \<circ> u) a = logic_subst (p \<circ> v) b"
    by (simp only: projected[OF ul, symmetric] projected[OF vr, symmetric] eq)
  obtain k where l: "\<forall>t\<in>?L. logic_subst k (logic_subst s t) = logic_subst (p \<circ> u) t"
    and h: "\<forall>t\<in>?R. logic_subst k (logic_subst r t) = logic_subst (p \<circ> v) t"
    using general[OF d d same] by blast
  have lift: "logic_subst (\<lambda>x. logic_subst restore (k x)) (logic_subst z t) = logic_subst w t"
    if mem: "(w,t) \<in> ?O" and inst: "logic_subst k (logic_subst z t) = logic_subst (p \<circ> w) t" for z w t
    using restored[OF mem] by (simp only: logic_subst_composition[symmetric] inst projected[OF mem, symmetric])
  show ?thesis by (intro exI[of _ "\<lambda>x. logic_subst restore (k x)"] conjI ballI)
    (rule lift; use l h in auto)+
qed

end
