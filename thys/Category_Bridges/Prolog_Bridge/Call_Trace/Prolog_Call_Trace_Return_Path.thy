theory Prolog_Call_Trace_Return_Path
  imports Prolog_Call_Trace_Machine_Rows Prolog_Call_Trace_Row_Shapes Prolog_Call_Trace_New_Marks
begin

abbreviation call_public_step where
  "call_public_step P \<equiv> prolog_call_trace_step snd (\<lambda>k. k \<in> lpp_builtin_signature)
    prolog_ranked_signature prolog_ranked_library (cut_rank_program (cut_program_back P))"

abbreviation call_public_state where
  "call_public_state rest p extra ss \<equiv> prolog_ranked_stack (call_attached_state rest p extra ss)"

fun call_public_action where
  "call_public_action (LPPMInteger v) = False"
| "call_public_action act = True"

lemma call_public_action_integer:
  "call_public_action act \<Longrightarrow> \<forall>v. act \<noteq> LPPMInteger v"
  by (cases act) simp_all

lemma call_attached_state_checked:
  fixes p :: "string \<Rightarrow> string"
  shows "call_checked_rows ss \<Longrightarrow> list_all prolog_checked_term extra \<Longrightarrow> list_all prolog_checked_goal rest \<Longrightarrow>
   list_all prolog_checked_entry (call_attached_state rest p extra ss)"
  by (rule call_attached_rows_checked) (use call_renamed_rows_checked[where p=p and extra=extra and ss=ss]
    in \<open>auto simp only: call_checked_rows_def\<close>)

lemma call_public_return_path:
  assumes trace: "lpp_no_return_trace fuel P reserved ss steps tt"
    and inverse: "\<And>x. p (p x) = x"
    and safe: "(\<Union>t\<in>set extra. vars_term t) \<inter> p ` lpp_no_return_trace_support P ss steps = {}"
    and scopes: "\<forall>act\<in>set (map fst steps). lpp_no_action_scope_safe rest act"
    and admitted: "\<forall>act\<in>set (map fst steps). call_public_action act"
    and initial: "call_checked_rows ss"
    and states: "\<forall>act uu. (act,uu)\<in>set steps \<longrightarrow> call_checked_rows uu"
    and extra: "list_all prolog_checked_term extra" and rest: "list_all prolog_checked_goal rest"
    and shape: "cut_program_shape P"
    and problem: "logic_cut_problem snd (cut_rank_program (cut_program_back P)) q modes"
  shows "prolog_public_trace (call_public_step P) (call_public_state rest p extra ss)
    (map (\<lambda>row. call_public_state rest p extra (snd row)) steps) (call_public_state rest p extra tt)"
  using trace safe scopes admitted initial states
proof (induct steps arbitrary: ss)
  case Nil then show ?case by simp
next
  case (Cons row steps)
  obtain act uu where row: "row=(act,uu)" by (cases row) simp
  have move: "lpp_no_return_step fuel P reserved ss act uu" and tail: "lpp_no_return_trace fuel P reserved uu steps tt"
    and ok: "call_public_action act" and target: "call_checked_rows uu"
    and sep: "lpp_no_action_scope_safe rest act" using Cons.prems row by auto
  have local_safe: "(\<Union>t\<in>set extra. vars_term t) \<inter> p ` lpp_no_return_step_support P ss act = {}"
    and tail_safe: "(\<Union>t\<in>set extra. vars_term t) \<inter> p ` lpp_no_return_trace_support P uu steps = {}"
    using Cons.prems(2) row by auto
  note step = call_noninteger_machine_rows[OF move call_public_action_integer[OF ok] inverse local_safe sep shape problem
    call_attached_state_checked[OF Cons.prems(5) extra rest] call_attached_state_checked[OF target extra rest]]
  have further: "prolog_public_trace (call_public_step P) (call_public_state rest p extra uu)
    (map (\<lambda>row. call_public_state rest p extra (snd row)) steps) (call_public_state rest p extra tt)"
    by (rule Cons.hyps[OF tail tail_safe _ _ target]) (use Cons.prems row in auto)
  show ?case using row step further by simp
qed

end
