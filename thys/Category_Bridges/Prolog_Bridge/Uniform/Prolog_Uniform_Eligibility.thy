theory Prolog_Uniform_Eligibility
  imports Prolog_Uniform_Recurrence
begin

definition prolog_uniform_eligible ::
  "(('f \<times> nat),'v) logic_cut_program \<Rightarrow> ('f \<times> nat) \<Rightarrow> bool list \<Rightarrow> nat \<Rightarrow> 'v list \<Rightarrow>
   (('f \<times> nat) logic_symbol,'v) fo_term list \<Rightarrow> (('f \<times> nat) logic_symbol,'v) fo_term list \<Rightarrow> bool" where
  "prolog_uniform_eligible P q modes c xs body argv = (
    (case logic_slice P q (length xs) of [] \<Rightarrow> False | j#js \<Rightarrow> j=c) \<and>
    c<length P \<and> P!c = (LAtom q (map SVar xs),[LogicAtom (LAtom q body)]) \<and>
    distinct xs \<and> length argv = length xs \<and> length body = length xs \<and>
    list_all (\<lambda>t. prolog_uniform_vars t \<subseteq> set xs \<and> arity_correct (logic_symbol_arity snd) t) body \<and>
    logic_query (logic_symbol_arity snd) (LogicUser q) modes (LAtom (LogicUser q) argv) \<and> list_all logic_ground argv)"

lemma prolog_uniform_eligible_sound:
  assumes checked: "prolog_uniform_eligible P q modes c xs body argv" and ordinary: "\<not>reserved q"
  shows "\<not>prolog_dispatch_terminates snd reserved builtin P q modes"
proof -
  obtain cs where first: "logic_slice P q (length xs) = c#cs"
    using checked by (auto simp: prolog_uniform_eligible_def split: list.splits)
  show ?thesis by (rule prolog_uniform_public_nontermination[where argv=argv and body=body and xs=xs and c=c and cs=cs and reserved=reserved])
    (use checked first ordinary in \<open>auto simp: prolog_uniform_eligible_def list_all_iff\<close>)
qed

end
