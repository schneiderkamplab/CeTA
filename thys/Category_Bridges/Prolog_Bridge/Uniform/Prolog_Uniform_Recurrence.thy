theory Prolog_Uniform_Recurrence
  imports Prolog_Uniform_Steps "Category_Prolog_Binary64_Bridge.Prolog_Public_Loop"
begin

fun prolog_uniform_vars where
  "prolog_uniform_vars (SVar x) = {x}"
| "prolog_uniform_vars (SFun f ts) = (\<Union>t\<in>set ts. prolog_uniform_vars t)"

abbreviation prolog_uniform_value where
  "prolog_uniform_value A t \<equiv> logic_variables t = {} \<and> logic_rational t \<and>
    logic_tree_arity_correct (logic_symbol_arity A) t"

lemma prolog_uniform_instance:
  assumes "arity_correct (logic_symbol_arity A) t"
    and "\<And>x. x\<in>prolog_uniform_vars t \<Longrightarrow> prolog_uniform_value A (s x)"
  shows "prolog_uniform_value A (logic_eval s t)"
  using assms
proof (induct t)
  case (SVar x) then show ?case by simp
next
  case (SFun f ts)
  have children: "prolog_uniform_value A (logic_eval s u)" if u: "u\<in>set ts" for u
    by (rule SFun.hyps[OF u]) (use SFun.prems u in \<open>auto simp: list_all_iff\<close>)
  show ?case using SFun.prems(1) children
    by (auto simp: logic_variables_def logic_subtree_function list_all_iff intro!: logic_rational_function)
qed

lemma prolog_uniform_initial_value:
  "logic_ground t \<Longrightarrow> arity_correct (logic_symbol_arity A) t \<Longrightarrow> prolog_uniform_value A (logic_embed t)"
  by (induct t) (auto simp: logic_variables_def logic_subtree_function list_all_iff intro!: logic_rational_function)

theorem prolog_uniform_public_nontermination:
  fixes xs :: "'v list" and argv :: "('f logic_symbol,'v) fo_term list" and q :: "'f"
  assumes first: "logic_slice P q (length xs) = c#cs" and index: "c<length P"
    and clause: "P!c = (LAtom q (map SVar xs),[LogicAtom (LAtom q body)])"
    and ordinary: "\<not>reserved q" and distinct: "distinct xs"
    and args: "length argv = length xs" and body: "length body = length xs"
    and vars: "\<And>t. t\<in>set body \<Longrightarrow> prolog_uniform_vars t \<subseteq> set xs"
    and ranked: "\<And>t. t\<in>set body \<Longrightarrow> arity_correct (logic_symbol_arity A) t"
    and query: "logic_query (logic_symbol_arity A) (LogicUser q) modes (LAtom (LogicUser q) argv)"
    and ground: "list_all logic_ground argv"
  shows "\<not>prolog_dispatch_terminates A reserved builtin P q modes"
proof -
  let ?C = "{LogicGoals [LogicAtom (LAtom q ts)] # es |ts es.
       length ts = length xs \<and> list_all (prolog_uniform_value A) ts}"
  let ?R = "prolog_dispatch_step A reserved builtin P"
  have initial_values: "\<forall>t\<in>set argv. prolog_uniform_value A (logic_embed t)"
    by (intro ballI prolog_uniform_initial_value) (use ground query in \<open>auto simp: list_all_iff logic_query_def\<close>)
  have initial: "[LogicGoals [LogicAtom (LAtom q (map logic_embed argv))]] \<in> ?C"
    using args initial_values by (auto simp: list_all_iff)
  have repeat: "\<exists>y\<in>?C. tranclp ?R x y" if member: "x\<in>?C" for x
  proof -
    obtain ts es where x: "x = LogicGoals [LogicAtom (LAtom q ts)] # es"
      and len: "length ts = length xs" and good: "list_all (prolog_uniform_value A) ts" using member by blast
    let ?v = "\<lambda>x. the (map_of (zip xs ts) x)"
    have assigned: "map ?v xs = ts" by (rule nth_equalityI)
      (use map_of_zip_nth[OF len[symmetric] distinct] len in auto)
    have good_map: "list_all (prolog_uniform_value A) (map ?v xs)" using good by (simp only: assigned)
    have val: "prolog_uniform_value A (?v z)" if "z\<in>set xs" for z
      using good_map that by (simp add: list_all_iff)
    let ?s = "\<lambda>x. if x\<in>set xs then ?v x else LVar x"
    have closed: "logic_variables (?v z) = {}" if "z\<in>set xs" for z using val[OF that] by blast
    have correct: "logic_rational (?v z) \<and> logic_tree_arity_correct (logic_symbol_arity A) (?v z)"
      if "z\<in>set xs" for z using val[OF that] by blast
    obtain rest where path: "tranclp ?R x (LogicGoals [LogicAtom (LAtom q (map (logic_eval ?s) body))] # rest)"
      using prolog_uniform_dispatch_iteration[where es=es and v="?v" and A=A and builtin=builtin and reserved=reserved and xs=xs and P=P and q=q and body=body,
        OF first index clause ordinary closed correct] by (simp only: x assigned; blast)
    have result: "prolog_uniform_value A (logic_eval ?s t)" if "t\<in>set body" for t
      by (rule prolog_uniform_instance[OF ranked[OF that]]) (use vars[OF that] val in auto)
    let ?next = "map (logic_eval ?s) body"
    have target_member: "LogicGoals [LogicAtom (LAtom q ?next)] # rest \<in> ?C"
      by (simp only: mem_Collect_eq; intro exI[of _ ?next] exI[of _ rest])
        (use result body in \<open>auto simp: list_all_iff\<close>)
    show ?thesis using path target_member by blast
  qed
  let ?start = "[LogicGoals [LogicAtom (LAtom q (map logic_embed argv))]]"
  have run: "\<exists>run. run 0 = ?start \<and> (\<forall>n. ?R (run n) (run (Suc n)))"
    by (rule prolog_recurrent_execution[where core="?start" and C="?C"])
      (rule rtranclp.rtrancl_refl, rule initial, rule repeat, assumption)
  show ?thesis using run query unfolding prolog_dispatch_terminates_def by blast
qed

end
