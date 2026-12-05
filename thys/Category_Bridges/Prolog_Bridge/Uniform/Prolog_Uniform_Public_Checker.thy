theory Prolog_Uniform_Public_Checker
  imports Prolog_Uniform_Eligibility "Category_Prolog_Binary64_Bridge.Prolog_Binary64_Public_Checker" "Category_LP_Library.LP_Prolog_Uniform_NO_XML"
begin

fun prolog_uniform_var_list where
  "prolog_uniform_var_list (SVar x) = [x]"
| "prolog_uniform_var_list (SFun f ts) = concat (map prolog_uniform_var_list ts)"

lemma prolog_uniform_vars_code [code]:
  "prolog_uniform_vars t = set (prolog_uniform_var_list t)"
  by (induction t) auto

definition prolog_uniform_public_query where
  "prolog_uniform_public_query cert = (case parse_xml_string lpp_uniform_parser cert of
    Right (profile,A,P,q,modes,c,xs,us,argv) \<Rightarrow>
      (let Q = cut_rank_program (cut_program_back P); key = (q,length modes) in
       if check_lpp_uniform_xml cert \<and> cut_ranked_no_input P argv \<and>
         prolog_uniform_eligible Q key modes c xs (map prolog_public_term us) (map prolog_public_term argv)
       then Some (Q,q,modes) else None)
    | _ \<Rightarrow> None)"

theorem prolog_uniform_public_verdict:
  assumes claim: "prolog_uniform_public_query cert = Some (Q,q,modes)"
  shows "\<not>prolog_dispatch_terminates snd (\<lambda>f. f\<in>lpp_builtin_signature) builtin Q (q,length modes) modes"
proof -
  obtain profile A P c xs us argv where parsed: "parse_xml_string lpp_uniform_parser cert =
      Right (profile,A,P,q,modes,c,xs,us,argv)"
    and checked: "check_lpp_uniform_xml cert" and eligible:
      "prolog_uniform_eligible Q (q,length modes) modes c xs (map prolog_public_term us) (map prolog_public_term argv)"
    using claim by (auto simp: prolog_uniform_public_query_def Let_def split: sum_bot.splits prod.splits if_splits)
  have ordinary: "(q,length modes)\<notin>lpp_builtin_signature" using checked parsed
    by (auto simp: check_lpp_uniform_xml_def list_all_iff)
  show ?thesis by (rule prolog_uniform_eligible_sound[where reserved="\<lambda>f. f\<in>lpp_builtin_signature", OF eligible ordinary])
qed

end
