theory TRS_Context_Sensitive_Equivalence
  imports Category_Properties.TRS_Context_Sensitive_Properties
    Rewriting_Sequence_Equivalence TRS_Representation CSR_Checker_Extensions.CSR_Innermost_Switch
begin
text \<open>The specification assigns positions to symbols. IsaFoR assigns
positions to symbol/arity pairs. Direct correspondence lifts the symbol map
to every arity. Checker bridges separately bind native maps to declared arities.\<close>
definition from_replacement_map :: "'f arity \<Rightarrow> ('f \<times> nat \<Rightarrow> nat set) \<Rightarrow> 'f \<Rightarrow> nat set" where
  "from_replacement_map A mu f = mu (f,A f)"
definition to_replacement_map :: "('f \<Rightarrow> nat set) \<Rightarrow> 'f \<times> nat \<Rightarrow> nat set" where
  "to_replacement_map mu = (\<lambda>(f,n). mu f)"
lemma replacement_map_roundtrip [simp]:
  "from_replacement_map A (to_replacement_map mu) = mu"
  by (rule ext) (simp add: from_replacement_map_def to_replacement_map_def)

lemma permitted_context_iff:
  assumes "context_correct A C"
  shows "permitted_context (from_replacement_map A mu) C \<longleftrightarrow>
    af_regarded_pos mu ((ctxt_apply_term (to_context C) t)) (hole_pos (to_context C))"
  using assms by (induct C) (auto simp: nth_append from_replacement_map_def to_signature_def)

lemma csstep_context_iff:
  "(s,t) \<in> csstep mu R \<longleftrightarrow>
    (\<exists>l r C sigma. (l,r) \<in> R \<and>
      af_regarded_pos mu ((ctxt_apply_term C (l \<cdot> sigma))) (hole_pos C) \<and>
      s = (ctxt_apply_term C (l \<cdot> sigma)) \<and> t = (ctxt_apply_term C (r \<cdot> sigma)))"
proof
  assume "(s,t) \<in> csstep mu R"
  then obtain p lr sigma where step: "(s,t) \<in> rstep_r_p_s R lr p sigma"
    and cond: "csstep_cond mu p s"
    unfolding csstep_def csstep_p_def by auto
  obtain l r where lr_def: "lr = (l,r)" by (cases lr) auto
  have lr: "(l,r) \<in> R" and p: "p \<in> poss s"
    and eq: "s = (ctxt_apply_term (ctxt_of_pos_term p s) (l \<cdot> sigma))"
      "t = (ctxt_apply_term (ctxt_of_pos_term p s) (r \<cdot> sigma))"
    using step by (auto simp: rstep_r_p_s_def Let_def lr_def)
  have active: "af_regarded_pos mu s p" by (rule csstep_cond_imp_af_regarded_pos[OF cond p])
  show "\<exists>l r C sigma. (l,r) \<in> R \<and>
      af_regarded_pos mu ((ctxt_apply_term C (l \<cdot> sigma))) (hole_pos C) \<and>
      s = (ctxt_apply_term C (l \<cdot> sigma)) \<and> t = (ctxt_apply_term C (r \<cdot> sigma))"
    apply (rule exI[of _ l], rule exI[of _ r], rule exI[of _ "ctxt_of_pos_term p s"], rule exI[of _ sigma])
    using lr active eq hole_pos_ctxt_of_pos_term[OF p] by metis
next
  assume "\<exists>l r C sigma. (l,r) \<in> R \<and>
      af_regarded_pos mu ((ctxt_apply_term C (l \<cdot> sigma))) (hole_pos C) \<and>
      s = (ctxt_apply_term C (l \<cdot> sigma)) \<and> t = (ctxt_apply_term C (r \<cdot> sigma))"
  then obtain l r C sigma where lr: "(l,r) \<in> R"
    and active: "af_regarded_pos mu ((ctxt_apply_term C (l \<cdot> sigma))) (hole_pos C)"
    and eq: "s = (ctxt_apply_term C (l \<cdot> sigma))" "t = (ctxt_apply_term C (r \<cdot> sigma))" by blast
  have pos: "hole_pos C \<in> poss s" unfolding eq by simp
  have cond: "csstep_cond mu (hole_pos C) s"
    by (rule af_regarded_pos_imp_csstep_cond[OF pos]) (simp add: eq active)
  show "(s,t) \<in> csstep mu R"
    unfolding csstep_def csstep_p_def
    apply (intro CollectI case_prodI exI[of _ "hole_pos C"])
    apply (rule exI[of _ s], rule exI[of _ t])
    using lr cond pos eq by (auto simp: rstep_r_p_s_def)
qed
lemma permitted_context_iff_lifted:
  "permitted_context mu C \<longleftrightarrow>
    af_regarded_pos (to_replacement_map mu) (ctxt_apply_term (to_context C) t) (hole_pos (to_context C))"
  by (induct C) (auto simp: nth_append to_replacement_map_def)

lemma context_sensitive_step_iff_lifted:
  "context_sensitive_step mu R s t \<longleftrightarrow>
    (to_term s,to_term t) \<in> csstep (to_replacement_map mu) (to_rules R)"
proof
  assume "context_sensitive_step mu R s t"
  then obtain l r C sigma where lr: "(l,r) \<in> R"
    and act: "permitted_context mu C"
    and eq: "s = fo_plug C (fo_subst sigma l)" "t = fo_plug C (fo_subst sigma r)"
    by (auto simp: context_sensitive_step_def)
  show "(to_term s,to_term t) \<in> csstep (to_replacement_map mu) (to_rules R)"
    unfolding csstep_context_iff
    apply (rule exI[of _ "to_term l"], rule exI[of _ "to_term r"])
    apply (rule exI[of _ "to_context C"], rule exI[of _ "to_substitution sigma"])
    using lr act eq permitted_context_iff_lifted by (auto simp: to_rules_def)
next
  assume "(to_term s,to_term t) \<in> csstep (to_replacement_map mu) (to_rules R)"
  then obtain l' r' C sigma where lr': "(l',r') \<in> to_rules R"
    and act: "af_regarded_pos (to_replacement_map mu) C\<langle>l' \<cdot> sigma\<rangle> (hole_pos C)"
    and eq: "to_term s = C\<langle>l' \<cdot> sigma\<rangle>" "to_term t = C\<langle>r' \<cdot> sigma\<rangle>"
    unfolding csstep_context_iff by blast
  obtain l r where lr: "(l,r) \<in> R" and l: "l' = to_term l" and r: "r' = to_term r"
    using lr' by (auto simp: to_rules_def)
  have se: "s = fo_plug (from_context C) (fo_subst (from_substitution sigma) l)"
    by (rule to_term_inj[THEN iffD1]) (use eq(1) in \<open>simp add: l\<close>)
  have te: "t = fo_plug (from_context C) (fo_subst (from_substitution sigma) r)"
    by (rule to_term_inj[THEN iffD1]) (use eq(2) in \<open>simp add: r\<close>)
  have "permitted_context mu (from_context C)"
    using act permitted_context_iff_lifted[of mu "from_context C" "l' \<cdot> sigma"] by simp
  then show "context_sensitive_step mu R s t"
    using lr se te unfolding context_sensitive_step_def by blast
qed

theorem trs_context_sensitive_terminates_iff_lifted:
  "trs_context_sensitive_terminates mu R \<longleftrightarrow>
    SN (csstep (to_replacement_map mu) (to_rules R))"
proof -
  interpret step_translation to_term from_term "context_sensitive_step mu R"
    "csstep (to_replacement_map mu) (to_rules R)"
    by unfold_locales (simp_all add: context_sensitive_step_iff_lifted)
  show ?thesis by (simp only: trs_context_sensitive_terminates_def termination_iff)
qed

lemma csstep_map_mono:
  assumes maps: "\<And>f n i. i < n \<Longrightarrow> i \<in> mu (f,n) \<Longrightarrow> i \<in> nu (f,n)"
  shows "csstep mu R \<subseteq> csstep nu R"
proof -
  have active: "\<And>C u. af_regarded_pos mu C\<langle>u\<rangle> (hole_pos C) \<Longrightarrow>
    af_regarded_pos nu C\<langle>u\<rangle> (hole_pos C)"
  proof -
    fix C u
    show "af_regarded_pos mu C\<langle>u\<rangle> (hole_pos C) \<Longrightarrow>
      af_regarded_pos nu C\<langle>u\<rangle> (hole_pos C)"
      by (induct C) (auto simp: nth_append intro: maps)
  qed
  show ?thesis
  proof
    fix st assume st: "st \<in> csstep mu R"
    obtain s t where eq: "st = (s,t)" by (cases st) auto
    show "st \<in> csstep nu R"
      using st active unfolding eq csstep_context_iff by blast
  qed
qed

lemma ranked_csstep_lift:
  "sig_step (to_signature A) (csstep mu R) \<subseteq>
    csstep (to_replacement_map (from_replacement_map A mu)) R"
proof
  fix st assume "st \<in> sig_step (to_signature A) (csstep mu R)"
  then obtain s t l r C sigma where st: "st = (s,t)" and lr: "(l,r) \<in> R"
    and wf: "funas_term s \<subseteq> to_signature A"
    and act: "af_regarded_pos mu C\<langle>l \<cdot> sigma\<rangle> (hole_pos C)"
    and eq: "s = C\<langle>l \<cdot> sigma\<rangle>" "t = C\<langle>r \<cdot> sigma\<rangle>"
    by (auto simp: sig_step_def csstep_context_iff)
  have ctxt: "context_correct A (from_context C)" using wf unfolding eq by simp
  have permitted: "permitted_context (from_replacement_map A mu) (from_context C)"
    using permitted_context_iff[OF ctxt, where mu=mu and t="l \<cdot> sigma"] act by simp
  have active: "af_regarded_pos (to_replacement_map (from_replacement_map A mu))
    C\<langle>l \<cdot> sigma\<rangle> (hole_pos C)"
    using permitted permitted_context_iff_lifted[of "from_replacement_map A mu" "from_context C" "l \<cdot> sigma"] by simp
  show "st \<in> csstep (to_replacement_map (from_replacement_map A mu)) R"
    unfolding st csstep_context_iff using lr active eq by blast
qed

lemma declared_map_lift_subset:
  assumes declared: "\<And>f n. map_of mu (f,n) \<noteq> None \<Longrightarrow> n = A f"
  shows "csstep (to_replacement_map (from_replacement_map A (mu_of mu))) R \<subseteq> csstep (mu_of mu) R"
proof (rule csstep_map_mono)
  fix f n i
  assume bound: "i < n" and active: "i \<in> to_replacement_map (from_replacement_map A (mu_of mu)) (f,n)"
  show "i \<in> mu_of mu (f,n)"
  proof (cases "map_of mu (f,n)")
    case None
    then show ?thesis using bound by (simp add: mu_of_def Let_def)
  next
    case (Some xs)
    have "n = A f" by (rule declared) (simp add: Some)
    then show ?thesis using active by (simp add: to_replacement_map_def from_replacement_map_def)
  qed
qed
end
