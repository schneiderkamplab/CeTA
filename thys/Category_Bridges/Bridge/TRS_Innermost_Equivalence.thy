theory TRS_Innermost_Equivalence
  imports Category_Properties.TRS_Innermost_Properties TRS_Representation
begin

text \<open>Matching, proper subterms and innermost steps translate directly.
No signature or variable-cardinality restriction is needed.\<close>
lemma normal_iff:
  "innermost_normal R t \<longleftrightarrow> to_term t \<in> NF_terms (lhss (to_rules R))"
proof -
  have match: "(\<exists>l r C sigma. (l,r) \<in> R \<and> t = fo_plug C (fo_subst sigma l))
    \<longleftrightarrow> (\<exists>C q sigma. to_term t = C\<langle>q \<cdot> sigma\<rangle> \<and> q \<in> lhss (to_rules R))"
  proof
    assume "\<exists>l r C sigma. (l,r) \<in> R \<and> t = fo_plug C (fo_subst sigma l)"
    then obtain l r C sigma where lr: "(l,r) \<in> R" and eq: "t = fo_plug C (fo_subst sigma l)" by blast
    show "\<exists>C q sigma. to_term t = C\<langle>q \<cdot> sigma\<rangle> \<and> q \<in> lhss (to_rules R)"
      apply (rule exI[of _ "to_context C"], rule exI[of _ "to_term l"], rule exI[of _ "to_substitution sigma"])
      using lr eq by (force simp: to_rules_def image_iff)
  next
    assume "\<exists>C q sigma. to_term t = C\<langle>q \<cdot> sigma\<rangle> \<and> q \<in> lhss (to_rules R)"
    then obtain C l r sigma where lr: "(l,r) \<in> R" and eq: "to_term t = C\<langle>to_term l \<cdot> sigma\<rangle>"
      by (force simp: to_rules_def image_iff)
    have t: "t = fo_plug (from_context C) (fo_subst (from_substitution sigma) l)"
      by (rule to_term_inj[THEN iffD1]) (use eq in \<open>simp\<close>)
    show "\<exists>l r C sigma. (l,r) \<in> R \<and> t = fo_plug C (fo_subst sigma l)"
      using lr t by blast
  qed
  show ?thesis unfolding innermost_normal_def NF_ctxt_subst using match by simp
qed

lemma proper_subterms_iff:
  "u \<in> proper_subterms t \<longleftrightarrow> to_term t \<rhd> to_term u"
  proof (induct t)
  case (SVar x)
  then show ?case by (simp add: supt_var)
next
  case (SFun f ts)
  have decomp: "Fun f (map to_term ts) \<rhd> to_term u \<longleftrightarrow>
    (\<exists>v\<in>set ts. to_term v = to_term u \<or> to_term v \<rhd> to_term u)"
  proof
    assume "Fun f (map to_term ts) \<rhd> to_term u"
    then show "\<exists>v\<in>set ts. to_term v = to_term u \<or> to_term v \<rhd> to_term u"
      by (cases rule: supt.cases) auto
  next
    assume "\<exists>v\<in>set ts. to_term v = to_term u \<or> to_term v \<rhd> to_term u"
    then obtain v where v: "v \<in> set ts" and rel: "to_term v = to_term u \<or> to_term v \<rhd> to_term u" by blast
    have mem: "to_term v \<in> set (map to_term ts)" using v by simp
    from rel show "Fun f (map to_term ts) \<rhd> to_term u"
    proof
      assume eq: "to_term v = to_term u"
      show ?thesis by (rule supt.arg) (use mem eq in simp)
    next
      assume step: "to_term v \<rhd> to_term u"
      show ?thesis by (rule supt.subt[OF mem step])
    qed
  qed
  show ?case using SFun decomp by auto
qed


lemma normal_subterms_iff:
  "(\<forall>u\<in>proper_subterms t. innermost_normal R u) \<longleftrightarrow>
    (\<forall>u \<lhd> to_term t. u \<in> NF_terms (lhss (to_rules R)))"
  using normal_iff proper_subterms_iff[of _ t] proper_subterms_iff[of "from_term _" t]
  by (metis to_from)

lemma innermost_step_iff:
  "innermost_step R s t \<longleftrightarrow> (to_term s, to_term t) \<in> irstep False (to_rules R)"
proof
  assume "innermost_step R s t"
  then obtain l r C sigma where lr: "(l,r) \<in> R"
    and nf: "\<forall>u\<in>proper_subterms (fo_subst sigma l). innermost_normal R u"
    and eq: "s = fo_plug C (fo_subst sigma l)" "t = fo_plug C (fo_subst sigma r)"
    unfolding innermost_step_def by blast
  have nf': "\<forall>u \<lhd> to_term l \<cdot> to_substitution sigma. u \<in> NF_terms (lhss (to_rules R))"
    using normal_subterms_iff[of "fo_subst sigma l" R] nf by simp
  show "(to_term s, to_term t) \<in> irstep False (to_rules R)"
    unfolding irstep_def
    apply (rule qrstepI[where C="to_context C" and \<sigma>="to_substitution sigma"
      and l="to_term l" and r="to_term r"])
    using nf' lr eq by (auto simp: to_rules_def)
next
  assume "(to_term s, to_term t) \<in> irstep False (to_rules R)"
  then obtain l' r' C sigma where lr': "(l',r') \<in> to_rules R"
    and nf: "\<forall>u \<lhd> l' \<cdot> sigma. u \<in> NF_terms (lhss (to_rules R))"
    and eq: "to_term s = C\<langle>l' \<cdot> sigma\<rangle>" "to_term t = C\<langle>r' \<cdot> sigma\<rangle>"
    unfolding irstep_def by (elim qrstepE) blast
  from lr' obtain l r where lr: "(l,r) \<in> R" and l: "l' = to_term l" and r: "r' = to_term r"
    by (auto simp: to_rules_def)
  have se: "s = fo_plug (from_context C) (fo_subst (from_substitution sigma) l)"
    by (rule to_term_inj[THEN iffD1]) (use eq(1) in \<open>simp add: l\<close>)
  have te: "t = fo_plug (from_context C) (fo_subst (from_substitution sigma) r)"
    by (rule to_term_inj[THEN iffD1]) (use eq(2) in \<open>simp add: r\<close>)
  have nf': "\<forall>u\<in>proper_subterms (fo_subst (from_substitution sigma) l). innermost_normal R u"
    using normal_subterms_iff[of "fo_subst (from_substitution sigma) l" R] nf by (simp add: l)
  show "innermost_step R s t"
    unfolding innermost_step_def using lr se te nf' by blast
qed

theorem trs_innermost_terminates_iff:
  "trs_innermost_terminates R \<longleftrightarrow> SN (irstep False (to_rules R))"
proof -
  have chains: "(\<exists>ts. \<forall>i. innermost_step R (ts i) (ts (Suc i))) \<longleftrightarrow>
    (\<exists>ts. \<forall>i. (ts i, ts (Suc i)) \<in> irstep False (to_rules R))"
  proof
    assume "\<exists>ts. \<forall>i. innermost_step R (ts i) (ts (Suc i))"
    then obtain ts where "\<forall>i. innermost_step R (ts i) (ts (Suc i))" by blast
    then show "\<exists>ts. \<forall>i. (ts i, ts (Suc i)) \<in> irstep False (to_rules R)"
      by (intro exI[of _ "to_term \<circ> ts"]) (simp add: innermost_step_iff)
  next
    assume "\<exists>ts. \<forall>i. (ts i, ts (Suc i)) \<in> irstep False (to_rules R)"
    then obtain ts where "\<forall>i. (ts i, ts (Suc i)) \<in> irstep False (to_rules R)" by blast
    then show "\<exists>ts. \<forall>i. innermost_step R (ts i) (ts (Suc i))"
      by (intro exI[of _ "from_term \<circ> ts"]) (simp add: innermost_step_iff)
  qed
  show ?thesis unfolding trs_innermost_terminates_def no_infinite_steps_def SN_defs using chains by blast
qed

corollary trs_innermost_nonterminates_iff:
  "(\<not> trs_innermost_terminates R) \<longleftrightarrow> \<not> SN (irstep False (to_rules R))"
  by (simp add: trs_innermost_terminates_iff)
end
