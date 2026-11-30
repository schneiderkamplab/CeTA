theory TRS_Spec_Base
  imports First_Order_Terms_Spec
begin

text \<open>An arity assigns each function symbol its number of arguments.
The symbol type supplies the alphabet; arity zero denotes a constant. The
alphabet may be infinite and need not contain constants. Shared raw term
operations are restricted here to terms respecting these arities.\<close>
type_synonym 'f arity = "'f \<Rightarrow> nat"

text \<open>Rewrite rules are pairs of first-order terms.\<close>
type_synonym ('f, 'v) rewriting_rules =
  "(('f, 'v) fo_term \<times> ('f, 'v) fo_term) set"

fun arity_correct :: "'f arity \<Rightarrow> ('f, 'v) fo_term \<Rightarrow> bool" where
  "arity_correct A (SVar x) = True"
| "arity_correct A (SFun f ts) = (A f = length ts \<and> list_all (arity_correct A) ts)"

text \<open>A correct substitution maps every variable to a signature-correct term.\<close>
definition substitution_correct ::
  "'f arity \<Rightarrow> ('w \<Rightarrow> ('f, 'v) fo_term) \<Rightarrow> bool" where
  "substitution_correct A s \<longleftrightarrow> (\<forall>x. arity_correct A (s x))"

text \<open>A correct context respects the signature at every node outside its hole.\<close>
fun context_correct ::
  "'f arity \<Rightarrow> ('f, 'v) fo_context \<Rightarrow> bool" where
  "context_correct A SHole = True"
| "context_correct A (SMore f ls C rs) =
    (A f = length ls + 1 + length rs \<and>
     list_all (arity_correct A) ls \<and> context_correct A C \<and>
     list_all (arity_correct A) rs)"

text \<open>A problem consists of finitely many signature-correct pairs. In
particular, variable left sides and extra right-side variables are not excluded.\<close>
definition trs_problem ::
  "'f arity \<Rightarrow> ('f, 'v) rewriting_rules \<Rightarrow> bool"
where
  "trs_problem A R \<longleftrightarrow> finite R \<and>
    (\<forall>(l,r)\<in>R. arity_correct A l \<and> arity_correct A r)"

text \<open>A rewrite step is a rule instance in an arbitrary signature-correct
context, using a substitution whose images respect the signature. For a valid
TRS problem, both endpoints consequently respect the signature.\<close>
definition fo_step ::
  "'f arity \<Rightarrow> ('f,'v) rewriting_rules \<Rightarrow> ('f, 'v) fo_term \<Rightarrow> ('f, 'v)
    fo_term \<Rightarrow> bool" where
  "fo_step A R s t \<longleftrightarrow>
    (\<exists>l r C sigma. (l,r) \<in> R \<and> context_correct A C \<and>
      substitution_correct A sigma \<and>
      s = fo_plug C (fo_subst sigma l) \<and>
      t = fo_plug C (fo_subst sigma r))"

end
