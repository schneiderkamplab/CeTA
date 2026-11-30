theory TRS_Representation
  imports Category_Properties.TRS_Properties TRS.Signature_Extension
begin

text \<open>The translations are structural bijections. The signature graph
records the arity of every function symbol.\<close>
fun to_term :: "('f,'v) fo_term \<Rightarrow> ('f,'v) term" where
  "to_term (SVar x) = Var x"
| "to_term (SFun f ts) = Fun f (map to_term ts)"
fun from_term :: "('f,'v) term \<Rightarrow> ('f,'v) fo_term" where
  "from_term (Var x) = SVar x"
| "from_term (Fun f ts) = SFun f (map from_term ts)"
lemma from_to [simp]: "from_term (to_term t) = t"
  by (induct t) (auto simp: map_idI)
lemma to_from [simp]: "to_term (from_term t) = t"
  by (induct t) (auto simp: map_idI)
lemma to_term_inj [simp]: "to_term s = to_term t \<longleftrightarrow> s = t"
  by (metis from_to)
definition to_signature :: "'f arity \<Rightarrow> ('f \<times> nat) set" where "to_signature A = {(f,n). A f = n}"
definition to_rules where "to_rules R = {(to_term l, to_term r) | l r. (l,r) \<in> R}"
definition from_rules where "from_rules R = {(from_term l, from_term r) | l r. (l,r) \<in> R}"
definition to_substitution where "to_substitution sigma = to_term \<circ> sigma"
definition from_substitution where "from_substitution sigma = from_term \<circ> sigma"
fun to_context where
  "to_context SHole = Hole"
| "to_context (SMore f ls C rs) = More f (map to_term ls) (to_context C) (map to_term rs)"
fun from_context where
  "from_context Hole = SHole"
| "from_context (More f ls C rs) = SMore f (map from_term ls) (from_context C) (map from_term rs)"
lemma contexts_roundtrip [simp]:
  "from_context (to_context C) = C" "to_context (from_context D) = D"
  by (induct C; simp add: map_idI) (induct D; simp add: map_idI)
lemma rules_roundtrip [simp]: "from_rules (to_rules R) = R" "to_rules (from_rules S) = S"
  by (auto simp: from_rules_def to_rules_def; metis from_to to_from)+
lemma substitutions_roundtrip [simp]:
  "from_substitution (to_substitution s) = s" "to_substitution (from_substitution sigma) = sigma"
  by (auto simp: from_substitution_def to_substitution_def fun_eq_iff)
lemma translate_subst [simp]:
  "to_term (fo_subst sigma t) = to_term t \<cdot> to_substitution sigma"
  by (induct t) (auto simp: to_substitution_def)
lemma translate_plug [simp]:
  "to_term (fo_plug C t) = (to_context C)\<langle>to_term t\<rangle>"
  by (induct C) auto
lemma correct_term_iff [simp]:
  "arity_correct A t \<longleftrightarrow> funas_term (to_term t) \<subseteq> to_signature A"
  by (induct t) (auto simp: to_signature_def list_all_iff)
lemma context_correct_iff [simp]:
  "context_correct A C \<longleftrightarrow> funas_ctxt (to_context C) \<subseteq> to_signature A"
  by (induct C) (auto simp: to_signature_def list_all_iff)
lemma substitution_correct_iff:
  "substitution_correct A sigma \<longleftrightarrow>
   (\<forall>x. funas_term (to_substitution sigma x) \<subseteq> to_signature A)"
  by (simp add: substitution_correct_def to_substitution_def)
lemma correct_rules:
  "trs_problem A R \<Longrightarrow> funas_trs (to_rules R) \<subseteq> to_signature A"
  by (fastforce simp: trs_problem_def to_rules_def funas_trs_def funas_rule_def)

lemma fo_step_imp_rstep:
  assumes "fo_step A R s t"
  shows "(to_term s,to_term t) \<in> rstep (to_rules R)"
proof -
  from assms obtain l r C sigma where lr: "(l,r) \<in> R"
    and eq: "s = fo_plug C (fo_subst sigma l)" "t = fo_plug C (fo_subst sigma r)"
    unfolding fo_step_def by blast
  show ?thesis
    unfolding eq
    apply (simp only: translate_plug translate_subst)
    apply (rule rstep.rstep[where C="to_context C" and \<sigma>="to_substitution sigma"
      and l="to_term l" and r="to_term r"])
    using lr by (auto simp: to_rules_def)
qed

text \<open>For reflection, repair substitution images of variables unused by the
rule to a variable. This matters: an arbitrary witness substitution may have
ill-sorted images outside the rule, even when its two instances are sorted.\<close>
lemma ranked_standard_step_iff:
  "(arity_correct A s \<and> arity_correct A t \<and> fo_step A R s t) \<longleftrightarrow>
    (to_term s, to_term t) \<in> sig_step (to_signature A) (rstep (to_rules R))"
proof
  assume "arity_correct A s \<and> arity_correct A t \<and> fo_step A R s t"
  then obtain l r C sigma where
    wf: "arity_correct A s" "arity_correct A t" and lr: "(l,r) \<in> R"
    and eq: "s = fo_plug C (fo_subst sigma l)"
      "t = fo_plug C (fo_subst sigma r)"
    by (auto simp: fo_step_def)
  have "(to_term s, to_term t) \<in> rstep (to_rules R)"
    unfolding eq
    apply (simp only: translate_plug translate_subst)
    apply (rule rstep.rstep[where C="to_context C" and \<sigma>="to_substitution sigma"
      and l="to_term l" and r="to_term r"])
    using lr by (auto simp: to_rules_def)
  then show "(to_term s, to_term t) \<in> sig_step (to_signature A) (rstep (to_rules R))"
    using wf by auto
next
  assume step: "(to_term s, to_term t) \<in> sig_step (to_signature A) (rstep (to_rules R))"
  then have wf: "funas_term (to_term s) \<subseteq> to_signature A"
    "funas_term (to_term t) \<subseteq> to_signature A" and rs:
    "(to_term s, to_term t) \<in> rstep (to_rules R)" by auto
  from rs obtain l' r' C sigma where lr': "(l',r') \<in> to_rules R"
    and eq: "to_term s = C\<langle>l' \<cdot> sigma\<rangle>" "to_term t = C\<langle>r' \<cdot> sigma\<rangle>"
    by (cases rule: rstep.cases) blast
  from lr' obtain l r where lr: "(l,r) \<in> R" and l: "l' = to_term l" and r: "r' = to_term r"
    by (auto simp: to_rules_def)
  let ?sigma = "\<lambda>x. if x \<in> vars_term l' \<union> vars_term r' then sigma x else Var undefined"
  have image: "\<And>x. funas_term (?sigma x) \<subseteq> to_signature A"
    using wf unfolding eq by (auto simp: funas_term_subst)
  have sub: "l' \<cdot> ?sigma = l' \<cdot> sigma" "r' \<cdot> ?sigma = r' \<cdot> sigma"
    by (auto intro: term_subst_eq)
  have ctxt: "context_correct A (from_context C)"
    using wf(1) unfolding eq by simp
  have subst: "substitution_correct A (from_substitution ?sigma)"
    using image by (simp add: substitution_correct_iff)
  have se: "s = fo_plug (from_context C) (fo_subst (from_substitution ?sigma) l)"
    by (rule to_term_inj[THEN iffD1]) (use eq(1) sub(1) in \<open>simp add: l\<close>)
  have te: "t = fo_plug (from_context C) (fo_subst (from_substitution ?sigma) r)"
    by (rule to_term_inj[THEN iffD1]) (use eq(2) sub(2) in \<open>simp add: r\<close>)
  have wf': "arity_correct A s" "arity_correct A t" using wf by simp_all
  show "arity_correct A s \<and> arity_correct A t \<and> fo_step A R s t"
    unfolding fo_step_def using wf' ctxt subst lr se te by blast
qed

lemma standard_step_iff:
  assumes "trs_problem A R"
  shows "fo_step A R s t \<longleftrightarrow>
    (to_term s, to_term t) \<in> sig_step (to_signature A) (rstep (to_rules R))"
  using ranked_standard_step_iff[of A s t R] fo_step_arity_correct[OF assms]
  by blast
end
