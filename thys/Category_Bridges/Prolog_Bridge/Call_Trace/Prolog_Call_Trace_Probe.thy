theory Prolog_Call_Trace_Probe
  imports Prolog_Call_Trace_Query
begin

definition prolog_ranked_library :: "(string \<times> nat) prolog_library_signature" where
  "prolog_ranked_library = \<lparr>prolog_empty_list = (''0:prolog_data_5b5d'',0),
    prolog_cons = (''2:prolog_data_2e'',2), prolog_is_list = (''1:is_list'',1),
    prolog_probe = (\<lambda>(f,k). if k=1 \<and> lpp_probe_name f then Some (f=''1:once'') else None)\<rparr>"

lemma prolog_goal_image_marks:
  "prolog_goal_image g h \<Longrightarrow> logic_goal_marks h = lp_cut_goal_scopes g"
  by (erule prolog_goal_image.cases; simp)

lemma prolog_goals_image_marks:
  "list_all2 prolog_goal_image gs hs \<Longrightarrow>
   \<Union>(logic_goal_marks ` set hs) = \<Union>(lp_cut_goal_scopes ` set gs)"
  by (induct rule: list_all2_induct) (auto dest: prolog_goal_image_marks)

lemma prolog_entry_image_marks:
  "prolog_entry_image e h \<Longrightarrow> logic_choice_marks h = lp_cut_entry_scopes e"
  by (erule prolog_entry_image.cases; simp add: prolog_goals_image_marks)

lemma prolog_stack_image_fresh:
  "prolog_stack_image s hs \<Longrightarrow> lp_cut_fresh m s = logic_fresh_mark m hs"
  by (induct rule: list_all2_induct)
    (auto simp: lp_cut_fresh_def logic_fresh_mark_def dest: prolog_entry_image_marks)

lemma prolog_checked_probe_entry:
  assumes name: "lpp_probe_name f" and pending: "list_all2 prolog_goal_image gs hs"
    and saved: "prolog_stack_image es bs"
    and outer: "lp_cut_fresh m (LPCGoals gs # es)"
    and inner: "lp_cut_fresh n (LPCBarrier m # LPCGoals gs # es)"
  shows "prolog_call_trace_step snd reserved sig prolog_ranked_library P
    (LogicGoals (LogicAtom (LAtom (f,1) [prolog_embed_term (Fun (LPCUser g) ts)]) # hs) # bs)
    (LogicGoals (LogicAtom (LAtom (g,length ts) (map prolog_embed_term ts)) # LogicCut m #
       (if f=''1:once'' then LogicSuccess else LogicFailure) # hs) # LogicBarrier n #
       LogicGoals ((if f=''1:once'' then LogicFailure else LogicSuccess) # hs) # LogicBarrier m # bs)"
proof -
  have tail_image: "prolog_stack_image (LPCGoals gs # es) (LogicGoals hs # bs)"
    using pending saved by (simp add: prolog_entry_image.goals)
  have inner_image: "prolog_stack_image (LPCBarrier m # LPCGoals gs # es) (LogicBarrier m # LogicGoals hs # bs)"
    using tail_image by (simp add: prolog_entry_image.barrier)
  show ?thesis using prolog_call_trace_step.probe[where f="(f,1)" and g="(g,length ts)"
    and keep="f=''1:once''" and L=prolog_ranked_library and args="map prolog_embed_term ts"
    and m=m and n=n and gs=hs and es=bs and A=snd and reserved=reserved and S=sig and P=P] name outer inner
    by (cases "f=''1:once''"; simp add: prolog_ranked_library_def prolog_stack_image_fresh[OF tail_image]
      prolog_stack_image_fresh[OF inner_image] map_map o_def)
qed

lemma prolog_checked_plain_probe:
  assumes checked: "lpp_no_plain_probe m n ss tt"
    and src: "prolog_stack_image ss src_stack" and tgt: "prolog_stack_image tt dst_stack"
  shows "prolog_call_trace_step snd reserved sig prolog_ranked_library P src_stack dst_stack"
proof -
  obtain f g ts gs payload saved where name: "lpp_probe_name f"
    and source: "map (\<lambda>e. (e,[] :: (string lp_cut_symbol,string) term list)) ss =
      (LPCGoals (LPCAtom (Fun (LPCUser f) [Fun (LPCUser g) ts])#gs),payload)#saved"
    and outer: "lp_cut_fresh m (LPCGoals gs#map fst saved)"
    and inner: "lp_cut_fresh n (LPCBarrier m#LPCGoals gs#map fst saved)"
    and target_eq: "map (\<lambda>e. (e,[] :: (string lp_cut_symbol,string) term list)) tt = lpp_probe_stack (Fun (LPCUser g) ts)
        (f=''1:once'') m n gs payload saved"
    by (rule lpp_no_return_probe_cases[OF checked[unfolded lpp_no_plain_probe_def]]) (rule that; assumption)
  have source_eq: "ss=LPCGoals (LPCAtom (Fun (LPCUser f) [Fun (LPCUser g) ts])#gs)#map fst saved"
    using arg_cong[OF source, of "map fst"] by (simp add: map_map o_def)
  have dst: "tt=LPCGoals (lpp_probe_goals (Fun (LPCUser g) ts) (f=''1:once'') m gs)#LPCBarrier n#
       LPCGoals (lpp_probe_else (f=''1:once'') gs)#LPCBarrier m#map fst saved"
    using arg_cong[OF target_eq, of "map fst"] by (simp add: lpp_probe_stack_def map_map o_def)
  obtain hs bs where pending: "list_all2 prolog_goal_image gs hs" and saved_image: "prolog_stack_image (map fst saved) bs"
    and orig: "src_stack = LogicGoals (LogicAtom (LAtom (f,1) [prolog_embed_term (Fun (LPCUser g) ts)]) # hs) # bs"
    using src[unfolded source_eq] by (auto simp: list_all2_Cons1 elim!: prolog_goals_imageE prolog_atom_imageE)
  let ?result = "LogicGoals (LogicAtom (LAtom (g,length ts) (map prolog_embed_term ts)) # LogicCut m #
       (if f=''1:once'' then LogicSuccess else LogicFailure) # hs) # LogicBarrier n #
       LogicGoals ((if f=''1:once'' then LogicFailure else LogicSuccess) # hs) # LogicBarrier m # bs"
  have read: "prolog_stack_image tt ?result" unfolding dst
    using pending saved_image by (cases "f=''1:once''"; simp add: lpp_probe_goals_def lpp_probe_else_def
      prolog_entry_image.intros prolog_goal_image.intros)
  have eq: "dst_stack = ?result" using prolog_stack_image_ranked[OF tgt] prolog_stack_image_ranked[OF read] by simp
  show ?thesis unfolding orig eq by (rule prolog_checked_probe_entry[OF name pending saved_image outer inner])
qed

end
