theory TRS_Outermost_Equivalence
  imports Category_Properties.TRS_Outermost_Properties
    Category_Specification_Bridges.TRS_Representation
    TRS.Outermost_Rewriting
begin
text \<open>Root matching and the strict-ancestor test translate directly on
arbitrary terms. No signature-extension assumption is needed.\<close>
lemma outermost_root_redex_iff:
  "outermost_root_redex R t \<longleftrightarrow>
    (\<exists>l\<in>fst ` to_rules R. \<exists>sigma. to_term t = l \<cdot> sigma)"
proof
  assume "outermost_root_redex R t"
  then obtain l r sigma where "(l,r) \<in> R" "t = fo_subst sigma l"
    by (auto simp: outermost_root_redex_def)
  then show "\<exists>l\<in>fst ` to_rules R. \<exists>sigma. to_term t = l \<cdot> sigma"
    by (force simp: to_rules_def)
next
  assume "\<exists>l\<in>fst ` to_rules R. \<exists>sigma. to_term t = l \<cdot> sigma"
  then obtain l r sigma where lr: "(l,r) \<in> R" and eq: "to_term t = to_term l \<cdot> sigma"
    by (force simp: to_rules_def)
  have term_eq: "t = fo_subst (from_substitution sigma) l"
    by (rule to_term_inj[THEN iffD1]) (use eq in simp)
  show "outermost_root_redex R t"
    using lr term_eq by (auto simp: outermost_root_redex_def)
qed

lemma outermost_all_positions:
  "(\<forall>q :: nat list. P q) \<longleftrightarrow> P [] \<and> (\<forall>i q. P (i # q))"
  by (metis list.exhaust)
lemma outermost_cond_single_more:
  "ostep_cond_single l (length ls # p) (Fun f (ls @ u # rs)) \<longleftrightarrow>
    ((\<not>(\<exists>sigma. Fun f (ls @ u # rs) = l \<cdot> sigma)) \<and> ostep_cond_single l p u)"
  unfolding ostep_cond_single_def
  apply (subst outermost_all_positions)
  by (auto simp: strict_prefix_def)
lemma outermost_cond_more:
  "ostep_cond Q (length ls # p) (Fun f (ls @ u # rs)) \<longleftrightarrow>
    ((\<forall>l\<in>Q. \<not>(\<exists>sigma. Fun f (ls @ u # rs) = l \<cdot> sigma)) \<and> ostep_cond Q p u)"
  unfolding ostep_cond_def
  by (auto simp: outermost_cond_single_more)

lemma outermost_above_iff:
  "outermost_above R C u \<longleftrightarrow>
    ostep_cond (fst ` to_rules R) (hole_pos (to_context C)) (to_term (fo_plug C u))"
proof (induct C)
  case SHole
  show ?case by (simp add: ostep_cond_def ostep_cond_single_def)
next
  case (SMore f ls C rs)
  show ?case using SMore.hyps outermost_root_redex_iff[of R "fo_plug (SMore f ls C rs) u"]
    using outermost_cond_more[where ls="map to_term ls" and rs="map to_term rs" and f=f]
    by simp
qed

lemma outermost_step_iff:
  "outermost_step R s t \<longleftrightarrow>
    (to_term s, to_term t) \<in> ostep (fst ` to_rules R) (to_rules R)"
proof
  assume "outermost_step R s t"
  then obtain l r C sigma where lr: "(l,r) \<in> R"
    and above: "outermost_above R C (fo_subst sigma l)"
    and eq: "s = fo_plug C (fo_subst sigma l)" "t = fo_plug C (fo_subst sigma r)"
    by (auto simp: outermost_step_def)
  have raw: "(to_term s,to_term t) \<in> rstep_r_p_s (to_rules R)
    (to_term l,to_term r) (hole_pos (to_context C)) (to_substitution sigma)"
    using lr unfolding eq by (auto simp: rstep_r_p_s_def Let_def to_rules_def)
  have cond: "ostep_cond (fst ` to_rules R) (hole_pos (to_context C)) (to_term s)"
    using outermost_above_iff[of R C "fo_subst sigma l"] above unfolding eq by simp
  have at_p: "(to_term s,to_term t) \<in> ostep_p (fst ` to_rules R) (to_rules R) (hole_pos (to_context C))"
    by (rule ostep_pI[OF raw cond])
  show "(to_term s,to_term t) \<in> ostep (fst ` to_rules R) (to_rules R)"
    using at_p unfolding ostep_def by blast
next
  assume step: "(to_term s, to_term t) \<in> ostep (fst ` to_rules R) (to_rules R)"
  obtain l' r' p sigma where raw:
    "(to_term s,to_term t) \<in> rstep_r_p_s (to_rules R) (l',r') p sigma"
    and cond: "ostep_cond (fst ` to_rules R) p (to_term s)"
    using step by (auto simp: ostep_defs)
  define C where "C = ctxt_of_pos_term p (to_term s)"
  have lr': "(l',r') \<in> to_rules R"
    and eq: "to_term s = C\<langle>l' \<cdot> sigma\<rangle>" "to_term t = C\<langle>r' \<cdot> sigma\<rangle>"
    and pos: "p \<in> poss (to_term s)"
    using raw by (auto simp: rstep_r_p_s_def Let_def C_def)
  from lr' obtain l r where lr: "(l,r) \<in> R" and l: "l' = to_term l" and r: "r' = to_term r"
    by (auto simp: to_rules_def)
  have se: "s = fo_plug (from_context C) (fo_subst (from_substitution sigma) l)"
    by (rule to_term_inj[THEN iffD1]) (use eq(1) in \<open>simp add: l\<close>)
  have te: "t = fo_plug (from_context C) (fo_subst (from_substitution sigma) r)"
    by (rule to_term_inj[THEN iffD1]) (use eq(2) in \<open>simp add: r\<close>)
  have hole: "hole_pos C = p" using pos by (simp add: C_def)
  have above: "outermost_above R (from_context C) (fo_subst (from_substitution sigma) l)"
    using outermost_above_iff[of R "from_context C" "fo_subst (from_substitution sigma) l"] cond
    by (simp only: se[symmetric] contexts_roundtrip hole)
  show "outermost_step R s t"
    unfolding outermost_step_def using lr se te above by blast
qed

lemma trs_outermost_terminates_iff:
  "trs_outermost_terminates R \<longleftrightarrow> SN (ostep (fst ` to_rules R) (to_rules R))"
proof -
  have chains: "(\<exists>ts. \<forall>i. outermost_step R (ts i) (ts (Suc i))) \<longleftrightarrow>
    (\<exists>ts. \<forall>i. (ts i, ts (Suc i)) \<in> ostep (fst ` to_rules R) (to_rules R))"
  proof
    assume "\<exists>ts. \<forall>i. outermost_step R (ts i) (ts (Suc i))"
    then obtain ts where "\<forall>i. outermost_step R (ts i) (ts (Suc i))" by blast
    then show "\<exists>ts. \<forall>i. (ts i, ts (Suc i)) \<in> ostep (fst ` to_rules R) (to_rules R)"
      by (intro exI[of _ "to_term \<circ> ts"]) (simp add: outermost_step_iff)
  next
    assume "\<exists>ts. \<forall>i. (ts i, ts (Suc i)) \<in> ostep (fst ` to_rules R) (to_rules R)"
    then obtain ts where "\<forall>i. (ts i, ts (Suc i)) \<in> ostep (fst ` to_rules R) (to_rules R)" by blast
    then show "\<exists>ts. \<forall>i. outermost_step R (ts i) (ts (Suc i))"
      by (intro exI[of _ "from_term \<circ> ts"]) (simp add: outermost_step_iff)
  qed
  show ?thesis unfolding trs_outermost_terminates_def no_infinite_steps_def SN_defs using chains by blast
qed
lemma trs_outermost_nonterminates_iff:
  "\<not> trs_outermost_terminates R \<longleftrightarrow>
    \<not> SN (ostep (fst ` to_rules R) (to_rules R))"
  by (simp only: trs_outermost_terminates_iff)
end
