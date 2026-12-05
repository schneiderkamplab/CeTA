theory Prolog_Call_Trace_Query
  imports "Category_Prolog_Binary64_Bridge.Prolog_Binary64_Public_Checker"
    "Category_Specifications.Prolog_Call_Trace_Spec" "Category_LP_Library.LP_Prolog_NO_Call_Trace_XML"
begin

definition prolog_call_trace_query where
  "prolog_call_trace_query xml = (case parse_xml_string lpp_call_trace_certificate_parser xml of
    Right (profile,version,P,q,modes,fuel,argv,initial_steps,a,rest,saved,reserved,vs,calls,edges) \<Rightarrow>
      (if check_lpp_call_trace_xml xml \<and> cut_ranked_no_input P argv
       then Some (cut_rank_program (cut_program_back P),q,modes) else None)
    | _ \<Rightarrow> None)"

lemma prolog_call_trace_checked_query:
  assumes parsed: "parse_xml_string lpp_call_trace_certificate_parser xml =
    Right (profile,version,P,q,modes,fuel,argv,initial_steps,a,rest,saved,reserved,vs,calls,edges)"
    and accepted: "check_lpp_call_trace_xml xml" and input: "cut_ranked_no_input P argv"
  shows "logic_query (logic_symbol_arity snd) (LogicUser (q,length modes)) modes
    (LAtom (LogicUser (q,length modes)) (map prolog_public_term argv))"
proof -
  have args: "list_all prolog_checked_term argv"
    using input by (simp add: cut_ranked_no_input_def prolog_checked_term_def cut_control_term_def
      prolog_checked_term_rank list_all_iff)
  show ?thesis by (rule prolog_checked_query[OF _ _ args])
    (use check_lpp_call_trace_xml_sound[OF parsed accepted] in auto)
qed

theorem prolog_call_trace_public_recurrence:
  assumes query: "logic_query (logic_symbol_arity A) (LogicUser p) modes (LAtom (LogicUser p) ts)"
    and reach: "rtranclp (prolog_call_trace_step A reserved sig L P)
      [LogicGoals [LogicAtom (LAtom p (map logic_embed ts))]] s"
    and member: "s \<in> C"
    and closed: "\<And>x. x \<in> C \<Longrightarrow> \<exists>y\<in>C. tranclp (prolog_call_trace_step A reserved sig L P) x y"
  shows "\<not> prolog_call_trace_terminates A reserved sig L P p modes"
  using prolog_recurrent_execution[OF reach member closed] query unfolding prolog_call_trace_terminates_def by blast

end
