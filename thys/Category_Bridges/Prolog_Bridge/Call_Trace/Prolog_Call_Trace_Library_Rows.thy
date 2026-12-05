theory Prolog_Call_Trace_Library_Rows
  imports Prolog_Call_Trace_Attachment
begin

lemma call_attached_list:
  assumes checked: "lpp_no_return_list fuel held ss tt"
  shows "prolog_call_trace_step A reserved sig prolog_ranked_library P
    (prolog_ranked_stack (lpc_no_attach_finite rest ss))
    (prolog_ranked_stack (lpc_no_attach_finite rest tt))"
  using checked
proof (induct fuel held ss tt rule: lpp_no_return_list.induct)
  case (1 fuel held f a gs payload saved tt)
  have f: "f=''1:is_list''" and obs: "lpp_check_list_observation fuel a = Some held"
    and target: "tt=(if held then (LPCGoals gs,payload)#saved else saved)" using 1 by simp_all
  let ?goals = "map prolog_ranked_goal (gs @ map (lp_cut_map (\<lambda>t. t\<cdot>lpc_no_return_finite_env payload)) rest)"
  let ?saved = "prolog_ranked_stack (lpc_no_attach_finite rest saved)"
  have arg: "prolog_proper_list prolog_ranked_library (prolog_embed_term a) = held"
    by (rule prolog_checked_list_observation[OF obs])
  show ?case
  proof (cases held)
    case True
    have proper: "prolog_proper_list prolog_ranked_library (prolog_embed_term a)" using arg True by simp
    note move = prolog_call_trace_step.list_success[OF proper,
      where gs="?goals" and es="?saved" and P=P and A=A and reserved=reserved and S=sig]
    show ?thesis using move by (simp add: f target True lp_cut_state_map_def lpc_no_attach_finite_def
      cut_rank_runtime_atom_def map_map o_def prolog_ranked_library_def prolog_ranked_term_image)
  next
    case False
    have improper: "\<not> prolog_proper_list prolog_ranked_library (prolog_embed_term a)" using arg False by simp
    note move = prolog_call_trace_step.list_failure[OF improper,
      where gs="?goals" and es="?saved" and P=P and A=A and reserved=reserved and S=sig]
    show ?thesis using move by (simp add: f target False lp_cut_state_map_def lpc_no_attach_finite_def
      cut_rank_runtime_atom_def map_map o_def prolog_ranked_library_def prolog_ranked_term_image)
  qed
qed simp_all

lemma call_attached_renamed_list:
  "lpp_no_return_list fuel held ss tt \<Longrightarrow>
   prolog_call_trace_step A reserved sig prolog_ranked_library P
     (prolog_ranked_stack (lpc_no_attach_finite rest (lpc_no_rename_rows p extra ss)))
     (prolog_ranked_stack (lpc_no_attach_finite rest (lpc_no_rename_rows p extra tt)))"
  by (rule call_attached_list[OF lpp_no_return_list_renamed])
lemma call_renamed_assignment:
 assumes checked: "lpp_no_return_is e ss tt"
   and inverse: "\<And>x. p (p x) = x"
   and safe: "(\<Union>t\<in>set extra. vars_term t) \<inter> p ` lpp_no_return_is_support ss = {}"
 shows "lpp_no_return_is e (lpc_no_rename_rows p extra ss) (lpc_no_rename_rows p extra tt)"
 using checked safe
proof (induct e ss tt rule: lpp_no_return_is.induct)
 case (1 e f a b gs payload saved tt)
 then obtain v where f: "f=''2:is''" and b: "b=lpp_machine_expression_term e"
   and evaluated: "lpp_machine_evaluate e=Some v"
   and target: "tt=(case lpp_machine_unifier a v of None \<Rightarrow> saved | Some mu \<Rightarrow>
     (LPCGoals (map (lp_cut_map (\<lambda>t. t\<cdot>mu)) gs),map (\<lambda>t. t\<cdot>mu) payload)#saved)"
   by (auto split: option.splits)
 have outside: "z\<notin>p ` vars_term a" if "z\<in>\<Union>(vars_term ` set extra)" for z
   using 1 that by auto
 show ?case
 proof (cases "lpp_machine_unifier a v")
   case None
   have rejected: "lpp_machine_unifier (a\<cdot>(Var \<circ> p)) v=None"
     by (simp only: lpp_machine_unifier_rename[OF inverse] None option.map)
   show ?thesis by (simp add: f b target None lpc_no_rename_rows_def
     lpp_machine_expression_rename[unfolded o_def] evaluated rejected)
 next
   case (Some mu)
   have fixed: "map (\<lambda>t. t\<cdot>lpc_conjugate_substitution p mu) extra=extra"
     by (rule lpc_substitution_fixes_ambient_terms,
       rule lpc_conjugate_supported_outside[where S="vars_term a" and substitution=mu, OF inverse],
       rule lpp_machine_unifier_support[OF Some], assumption, rule outside)
   have mapped: "lpp_machine_unifier (a\<cdot>(Var \<circ> p)) v = Some (lpc_conjugate_substitution p mu)"
     by (simp only: lpp_machine_unifier_rename[OF inverse] Some option.map)
   show ?thesis by (simp add: f b target Some lpc_no_rename_rows_def map_map o_def lp_cut_map_comp
     lpp_machine_expression_rename[unfolded o_def] evaluated mapped[unfolded o_def]
     lpc_conjugate_substitution_apply[OF inverse, unfolded o_def] fixed)
 qed
qed simp_all

end
