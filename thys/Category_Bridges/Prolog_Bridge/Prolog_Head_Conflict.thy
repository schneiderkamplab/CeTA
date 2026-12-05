theory Prolog_Head_Conflict
  imports "Category_Specifications.Prolog_Execution_Spec"
begin

text \<open>Two constant disagreements suffice for the archived backtracking
steps. A clause can require a different constant at one position, or require
the same argument at two positions occupied by different constants.\<close>

inductive prolog_head_conflict where
  distinct_heads: "i < length ts \<Longrightarrow> i < length args \<Longrightarrow> ts!i = LFun f [] \<Longrightarrow>
    args!i = SFun g [] \<Longrightarrow> f \<noteq> g \<Longrightarrow> prolog_head_conflict ts args"
| repeated: "i < length ts \<Longrightarrow> j < length ts \<Longrightarrow> i < length args \<Longrightarrow> j < length args \<Longrightarrow>
    ts!i = LFun f [] \<Longrightarrow> ts!j = LFun g [] \<Longrightarrow> args!i = args!j \<Longrightarrow> f \<noteq> g \<Longrightarrow> prolog_head_conflict ts args"

fun prolog_constant_clash where
  "prolog_constant_clash (SFun f []) (SFun g []) = (f \<noteq> g)"
| "prolog_constant_clash _ _ = False"

definition prolog_check_head_conflict where
  "prolog_check_head_conflict ts args = (let positions = [0..<min (length ts) (length args)] in
    list_ex (\<lambda>i. prolog_constant_clash (ts!i) (args!i) \<or>
      list_ex (\<lambda>j. args!i = args!j \<and> prolog_constant_clash (ts!i) (ts!j)) positions) positions)"

lemma prolog_constant_clash_cases:
  "prolog_constant_clash a b \<Longrightarrow> \<exists>f g. a = SFun f [] \<and> b = SFun g [] \<and> f \<noteq> g"
  by (induct a b rule: prolog_constant_clash.induct) auto

lemma prolog_check_head_conflict_sound:
  assumes "prolog_check_head_conflict ts args"
  shows "prolog_head_conflict (map logic_embed ts) args"
proof -
  from assms obtain i where i: "i < length ts" "i < length args" and conflict:
    "prolog_constant_clash (ts!i) (args!i) \<or>
      (\<exists>j. j < length ts \<and> j < length args \<and> args!i = args!j \<and> prolog_constant_clash (ts!i) (ts!j))"
    by (auto simp: prolog_check_head_conflict_def Let_def list_ex_iff; blast)
  from conflict show ?thesis
  proof
    assume "prolog_constant_clash (ts!i) (args!i)"
    then obtain f g where "ts!i = SFun f []" "args!i = SFun g []" "f \<noteq> g"
      using prolog_constant_clash_cases by blast
    with i show ?thesis by (auto intro!: prolog_head_conflict.distinct_heads[where i=i])
  next
    assume "\<exists>j. j < length ts \<and> j < length args \<and> args!i = args!j \<and> prolog_constant_clash (ts!i) (ts!j)"
    then obtain j f g where "j < length ts" "j < length args" "args!i = args!j"
      "ts!i = SFun f []" "ts!j = SFun g []" "f \<noteq> g" using prolog_constant_clash_cases by blast
    with i show ?thesis by (auto intro!: prolog_head_conflict.repeated[where i=i and j=j])
  qed
qed

lemma prolog_subst_constant[simp]: "logic_subst s (LFun f []) = LFun f []"
  by (subst logic_subst.code; simp)

lemma prolog_head_conflict_sound:
  assumes conflict: "prolog_head_conflict ts args"
  shows "map (logic_subst s) ts \<noteq> map (logic_subst s \<circ> logic_eval (LVar \<circ> r)) args"
proof
  assume eq: "map (logic_subst s) ts = map (logic_subst s \<circ> logic_eval (LVar \<circ> r)) args"
  have at_index: "logic_subst s (ts!k) = logic_subst s (logic_eval (LVar \<circ> r) (args!k))"
    if "k < length ts" "k < length args" for k
    using arg_cong[OF eq, where f="\<lambda>xs. xs!k"] that by simp
  from conflict show False
  proof cases
    case (distinct_heads i f g)
    with at_index[of i] show False by simp
  next
    case (repeated i j f g)
    with at_index[of i] at_index[of j] show False by (auto; metis logic_tree.inject)
  qed
qed

lemma prolog_backtrack_conflict:
  assumes index: "c < length Q" and head: "fst (Q!c) = LAtom q args"
    and fresh: "logic_freshening r (ts @ concat (map logic_goal_terms gs))
      (args @ concat (map logic_goal_terms (snd (Q!c))))"
    and conflict: "prolog_head_conflict ts args"
  shows "prolog_execution_step A reserved sig Q (LogicClause (LogicAtom (LAtom p ts)#gs) c m#es) es"
proof (rule prolog_execution_step.ordinary)
  show "prolog_ordinary reserved Q (LogicClause (LogicAtom (LAtom p ts)#gs) c m#es)" by simp
  show "logic_cut_step A logic_rational Q (LogicClause (LogicAtom (LAtom p ts)#gs) c m#es) es"
    by (rule logic_cut_step.backtrack[where r=r]; use index head fresh prolog_head_conflict_sound[OF conflict] in auto)
qed

end
