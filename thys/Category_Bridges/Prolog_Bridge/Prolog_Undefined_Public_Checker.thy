theory Prolog_Undefined_Public_Checker
  imports Prolog_Undefined Prolog_Binary64_Public_Checker "Category_LP_Library.LP_Prolog_Undefined_XML"
begin

definition prolog_undefined_program_parser where
  "prolog_undefined_program_parser = xml_many (STR ''program'') (XMLdo (STR ''clause'') {
      h\<leftarrow>xml_singleton (STR ''head'') lpc_term_parser id;
      body\<leftarrow>xml_many (STR ''body'') lpc_goal_parser id; xml_return (h,body)}) id"

definition prolog_undefined_public_query where
  "prolog_undefined_public_query program_xml cert = (case
    (parse_xml_string prolog_undefined_program_parser program_xml, parse_xml_string lpp_undefined_parser cert) of
    (Right P, Right (profile,D,q,modes)) \<Rightarrow>
      (let Q = cut_rank_program (cut_program_back P) in
       if check_lpp_undefined_xml cert \<and> cut_ranked_no_input P [] \<and>
         map (\<lambda>cl. logic_predicate (fst cl)) Q = D
       then Some (Q,q,modes) else None)
    | _ \<Rightarrow> None)"

theorem prolog_undefined_public_verdict:
  assumes claim: "prolog_undefined_public_query program_xml cert = Some (Q,q,modes)"
  shows "prolog_dispatch_terminates snd (\<lambda>f. f\<in>lpp_builtin_signature) builtin Q (q,length modes) modes"
proof -
  obtain P profile D where parsed: "parse_xml_string lpp_undefined_parser cert = Right (profile,D,q,modes)"
    and checked: "check_lpp_undefined_xml cert" and defs: "map (\<lambda>cl. logic_predicate (fst cl)) Q = D"
    and program: "Q = cut_rank_program (cut_program_back P)"
    using claim by (auto simp: prolog_undefined_public_query_def Let_def split: sum_bot.splits prod.splits if_splits)
  have ordinary: "(q,length modes) \<notin> lpp_builtin_signature" and missing: "(q,length modes) \<notin> set D"
    using checked parsed by (simp_all add: check_lpp_undefined_xml_def)
  have absent: "\<not> (\<exists>args body. (LAtom (q,length modes) args,body) \<in> set Q \<and> length args = length modes)"
  proof
    assume "\<exists>args body. (LAtom (q,length modes) args,body) \<in> set Q \<and> length args = length modes"
    then obtain args body where mem: "(LAtom (q,length modes) args,body) \<in> set Q" by blast
    have "logic_predicate (fst (LAtom (q,length modes) args,body)) \<in> set (map (\<lambda>cl. logic_predicate (fst cl)) Q)"
      unfolding set_map by (rule imageI[OF mem])
    with missing defs show False by simp
  qed
  show ?thesis by (rule prolog_undefined_terminates) (use ordinary absent in auto)
qed

end
