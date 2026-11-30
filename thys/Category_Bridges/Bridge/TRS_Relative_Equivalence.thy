theory TRS_Relative_Equivalence
  imports Category_Properties.TRS_Relative_Properties Rewriting_Sequence_Equivalence TRS_Representation
begin

lemma ranked_standard_finite_steps_iff:
  "finite_steps (\<lambda>u v. arity_correct A u \<and> arity_correct A v \<and> fo_step A R u v) s t
    \<longleftrightarrow> (to_term s,to_term t) \<in> (sig_step (to_signature A) (rstep (to_rules R)))^*"
proof -
  interpret step_translation to_term from_term
    "\<lambda>u v. arity_correct A u \<and> arity_correct A v \<and> fo_step A R u v"
    "sig_step (to_signature A) (rstep (to_rules R))"
    by unfold_locales (simp_all only: from_to to_from ranked_standard_step_iff)
  show ?thesis by (rule finite_steps_iff)
qed

lemma ranked_relative_step_iff:
  "(\<exists>u v.
      finite_steps (\<lambda>x y. arity_correct A x \<and> arity_correct A y \<and> fo_step A S x y) s u \<and>
      (arity_correct A u \<and> arity_correct A v \<and> fo_step A R u v) \<and>
      finite_steps (\<lambda>x y. arity_correct A x \<and> arity_correct A y \<and> fo_step A S x y) v t)
    \<longleftrightarrow> (to_term s,to_term t) \<in>
      relto (sig_step (to_signature A) (rstep (to_rules R)))
        (sig_step (to_signature A) (rstep (to_rules S)))"
  unfolding ranked_standard_finite_steps_iff
  unfolding ranked_standard_step_iff
  by (auto; metis to_from)

lemma standard_finite_steps_iff:
  assumes problem: "trs_problem A R"
  shows "finite_steps (fo_step A R) s t \<longleftrightarrow>
    (to_term s,to_term t) \<in> (sig_step (to_signature A) (rstep (to_rules R)))^*"
proof -
  interpret step_translation to_term from_term "fo_step A R"
    "sig_step (to_signature A) (rstep (to_rules R))"
    by unfold_locales (simp_all add: standard_step_iff[OF problem])
  show ?thesis by (rule finite_steps_iff)
qed

lemma relative_step_iff:
  assumes strict: "trs_problem A R" and weak: "trs_problem A S"
  shows "relative_step A R S s t \<longleftrightarrow> (to_term s,to_term t) \<in>
    relto (sig_step (to_signature A) (rstep (to_rules R)))
      (sig_step (to_signature A) (rstep (to_rules S)))"
  unfolding relative_step_def standard_finite_steps_iff[OF weak] standard_step_iff[OF strict]
  by (auto; metis to_from)

theorem trs_relative_terminates_iff_signature:
  assumes problem: "relative_problem A R S"
  shows "trs_relative_terminates A R S \<longleftrightarrow>
    SN_rel (sig_step (to_signature A) (rstep (to_rules R)))
      (sig_step (to_signature A) (rstep (to_rules S)))"
proof -
  interpret step_translation to_term from_term "relative_step A R S"
    "relto (sig_step (to_signature A) (rstep (to_rules R)))
      (sig_step (to_signature A) (rstep (to_rules S)))"
    by unfold_locales (use problem in \<open>simp_all add: relative_step_iff relative_problem_def\<close>)
  show ?thesis by (simp only: trs_relative_terminates_def termination_iff SN_rel_defs)
qed

text \<open>A nonterminating ranked run remains a run when more symbols are
admitted. This direction needs no signature-extension condition.\<close>
lemma relative_signature_nontermination_mono:
  assumes inclusion: "F \<subseteq> G"
    and nontermination: "\<not> SN_rel (sig_step F (rstep R)) (sig_step F (rstep S))"
  shows "\<not> SN_rel (sig_step G (rstep R)) (sig_step G (rstep S))"
proof
  assume sn: "SN_rel (sig_step G (rstep R)) (sig_step G (rstep S))"
  have strict: "sig_step F (rstep R) \<subseteq> sig_step G (rstep R)"
    and weak: "sig_step F (rstep S) \<subseteq> sig_step G (rstep S)"
    using inclusion unfolding sig_step_def by auto
  from SN_rel_mono[OF strict weak sn] nontermination show False by contradiction
qed

text \<open>Relative termination is not generally invariant under signature
extension. Either a symbol of arity at least two, or the variable condition on
weak rules, suffices. These are hypotheses of the bridge, not hidden changes
to the category definition.\<close>
definition relative_extension_condition where
  "relative_extension_condition A S \<longleftrightarrow>
    (\<exists>f. A f > 1) \<or>
    (\<forall>l r. (l,r) \<in> to_rules S \<longrightarrow> vars_term r \<subseteq> vars_term l)"

lemma ordinary_relative_implies_ranked:
  assumes sn: "SN_rel (rstep (to_rules R)) (rstep (to_rules S))"
  shows "trs_relative_terminates A R S"
proof -
  have "SN_rel {(s,t). fo_step A R s t} {(s,t). fo_step A S s t}"
    by (rule relative_direct_simulation[OF sn, where f=to_term])
      (auto intro: fo_step_imp_rstep)
  then show ?thesis
    unfolding trs_relative_terminates_def no_infinite_steps_def relative_step_def
      finite_steps_relation SN_rel_defs SN_defs
    by blast
qed

theorem trs_relative_terminates_iff:
  assumes problem: "relative_problem A R S"
    and extension: "relative_extension_condition A S"
  shows "trs_relative_terminates A R S \<longleftrightarrow> SN_rel (rstep (to_rules R)) (rstep (to_rules S))"
proof
  assume sn: "trs_relative_terminates A R S"
  have F: "funas_trs (to_rules R) \<subseteq> to_signature A"
    "funas_trs (to_rules S) \<subseteq> to_signature A"
    using problem correct_rules unfolding relative_problem_def by blast+
  have restricted: "SN_rel (sig_step (to_signature A) (rstep (to_rules R)))
    (sig_step (to_signature A) (rstep (to_rules S)))"
    using sn by (simp add: trs_relative_terminates_iff_signature[OF problem])
  from extension show "SN_rel (rstep (to_rules R)) (rstep (to_rules S))"
    unfolding relative_extension_condition_def
  proof
    assume "\<exists>f. A f > 1"
    then have "\<exists>f n. (f,n) \<in> to_signature A \<and> n > 1"
      by (auto simp: to_signature_def)
    then show ?thesis by (rule sig_ext_relative_rewriting_non_unary[OF _ F restricted])
  next
    assume "\<forall>l r. (l,r) \<in> to_rules S \<longrightarrow> vars_term r \<subseteq> vars_term l"
    then show ?thesis by (intro sig_ext_relative_rewriting_var_cond[OF _ F restricted]) blast
  qed
next
  show "SN_rel (rstep (to_rules R)) (rstep (to_rules S)) \<Longrightarrow> trs_relative_terminates A R S"
    by (rule ordinary_relative_implies_ranked)
qed
corollary trs_relative_nonterminates_iff:
  "relative_problem A R S \<Longrightarrow> relative_extension_condition A S \<Longrightarrow>
    (\<not> trs_relative_terminates A R S) \<longleftrightarrow> \<not> SN_rel (rstep (to_rules R)) (rstep (to_rules S))"
  by (simp add: trs_relative_terminates_iff)
end
