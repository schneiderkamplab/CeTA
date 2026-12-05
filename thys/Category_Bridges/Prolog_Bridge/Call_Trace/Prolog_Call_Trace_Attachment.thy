theory Prolog_Call_Trace_Attachment
  imports Prolog_Call_Trace_Probe
begin

lemma prolog_public_list_cons:
  "prolog_proper_list prolog_ranked_library (LFun (LogicUser (''2:prolog_data_2e'',Suc (Suc 0))) [h,t]) =
   prolog_proper_list prolog_ranked_library t"
  using prolog_proper_list.cons[where L=prolog_ranked_library and h=h and t=t]
  by (auto simp: numeral_2_eq_2 prolog_ranked_library_def elim: prolog_proper_list.cases)

lemma prolog_public_list_observation:
  assumes "lpp_list_observation v b"
  shows "prolog_proper_list prolog_ranked_library (cut_rank_tree (cut_tree_back v)) = b"
  using assms
proof induction
  case nil show ?case using prolog_proper_list.nil[where L=prolog_ranked_library] by (simp add: prolog_ranked_library_def)
next
  case (cons t b h) then show ?case by (simp add: prolog_public_list_cons)
next
  case (other f ts)
  then show ?case by (cases f; auto simp: numeral_2_eq_2 prolog_ranked_library_def elim: prolog_proper_list.cases dest: arg_cong[where f=length])
qed

lemma prolog_checked_list_observation:
  "lpp_check_list_observation fuel t = Some b \<Longrightarrow> prolog_proper_list prolog_ranked_library (prolog_embed_term t) = b"
  using prolog_public_list_observation[OF lpp_check_list_observation_sound[where eta=LPIVar and t=t and b=b and fuel=fuel]]
  by (simp only: prolog_ranked_term_image)

lemma prolog_caller_goal_substitution:
  "lp_cut_map (\<lambda>t. t\<cdot>mu) (lp_cut_map (\<lambda>t. t\<cdot>lpc_no_return_finite_env payload) g) =
   lp_cut_map (\<lambda>t. t\<cdot>lpc_no_return_finite_env (map (\<lambda>t. t\<cdot>mu) payload)) g"
proof -
  have env: "lpc_no_return_finite_env payload \<circ>\<^sub>s mu = lpc_no_return_finite_env (map (\<lambda>t. t\<cdot>mu) payload)"
    by (rule ext; simp add: lpc_no_return_finite_env_def subst_compose_def)
  show ?thesis by (simp add: map_map o_def lp_cut_map_comp subst_subst_compose[symmetric] env del: subst_subst_compose)
qed

lemma prolog_attached_assignment:
  "lpp_no_return_is e ss tt \<Longrightarrow> lpp_machine_no_step fuel P (lpc_no_attach_finite rest ss)
    (LPPMIs e) (lpc_no_attach_finite rest tt)"
  by (induct e ss tt rule: lpp_no_return_is.induct)
    (auto simp: lpc_no_attach_finite_def prolog_caller_goal_substitution split: option.splits)

lemma prolog_attached_comparison:
  "lpp_no_return_compare l r held ss tt \<Longrightarrow> lpp_machine_no_step fuel P (lpc_no_attach_finite rest ss)
    (LPPMCompare l r held) (lpc_no_attach_finite rest tt)"
proof (induct l r held ss tt rule: lpp_no_return_compare.induct)
 case (1 left right held f a b gs payload saved tt)
 then obtain comparison reversed x y where name: "lpp_source_comparison f=Some (comparison,reversed)"
   and left: "lpp_machine_evaluate left=Some x" and right: "lpp_machine_evaluate right=Some y"
   and a: "a=lpp_machine_expression_term left" and b: "b=lpp_machine_expression_term right"
   and held: "held=lpp_integer_compare comparison
     (fst (lpp_machine_fraction (if reversed then y else x)) * snd (lpp_machine_fraction (if reversed then x else y)))
     (fst (lpp_machine_fraction (if reversed then x else y)) * snd (lpp_machine_fraction (if reversed then y else x)))"
   and tt: "tt=(if held then (LPCGoals gs,payload)#saved else saved)"
   by (auto simp: lpp_no_return_comparison_value_def split: option.splits prod.splits)
 show ?case using name left right a b held tt
   by (cases held; cases reversed; cases "lpp_machine_fraction x"; cases "lpp_machine_fraction y"; simp_all add: lpc_no_attach_finite_def)
qed simp_all

end
