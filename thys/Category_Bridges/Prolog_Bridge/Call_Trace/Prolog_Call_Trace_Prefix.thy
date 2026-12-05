theory Prolog_Call_Trace_Prefix
  imports Prolog_Call_Trace_Probe
begin

fun prolog_call_supported where
  "prolog_call_supported P s (LPPMProbe m n) = True"
| "prolog_call_supported P s act = prolog_supported_row P s act"

fun prolog_call_prefix_check where
  "prolog_call_prefix_check P s [] = True"
| "prolog_call_prefix_check P s ((a,t)#rest) =
    (prolog_call_supported P s a \<and> list_all prolog_checked_entry t \<and> prolog_call_prefix_check P t rest)"

lemma prolog_call_supported_step:
  assumes checked: "lpp_machine_no_step fuel P s act t" and supported: "prolog_call_supported P s act"
    and correct: "list_all prolog_checked_entry s" and src: "prolog_stack_image s hs"
    and tgt: "prolog_stack_image t ht" and shape: "cut_program_shape P"
    and program: "logic_cut_problem snd (cut_rank_program (cut_program_back P)) q modes"
  shows "prolog_call_trace_step snd (\<lambda>p. p \<in> lpp_builtin_signature) prolog_ranked_signature prolog_ranked_library
    (cut_rank_program (cut_program_back P)) hs ht"
proof (cases act)
  case (LPPMProbe m n)
  have "lpp_no_plain_probe m n s t" using checked LPPMProbe by simp
  then show ?thesis by (rule prolog_checked_plain_probe[OF _ src tgt])
qed (use supported in \<open>auto simp only: prolog_call_supported.simps intro!: prolog_call_trace_step.base prolog_checked_row[OF checked _ program shape src tgt] prolog_supported_row_sound[OF _ correct]\<close>)

lemma prolog_call_checked_prefix:
  assumes trace: "lpp_checked_builtin_trace (lpp_machine_no_step fuel P) s steps t"
    and supported: "prolog_call_prefix_check P s steps" and correct: "list_all prolog_checked_entry s"
    and shape: "cut_program_shape P"
    and program: "logic_cut_problem snd (cut_rank_program (cut_program_back P)) q modes"
  shows "rtranclp (prolog_call_trace_step snd (\<lambda>p. p \<in> lpp_builtin_signature) prolog_ranked_signature
    prolog_ranked_library (cut_rank_program (cut_program_back P))) (prolog_ranked_stack s) (prolog_ranked_stack t)"
  using trace supported correct
proof (induct steps arbitrary: s)
  case Nil then show ?case by simp
next
  case (Cons row rest)
  obtain a u where row: "row=(a,u)" by (cases row) simp
  have move: "lpp_machine_no_step fuel P s a u" and tail: "lpp_checked_builtin_trace (lpp_machine_no_step fuel P) u rest t"
    and ok: "prolog_call_supported P s a" and state: "list_all prolog_checked_entry u"
    and further: "prolog_call_prefix_check P u rest" using Cons.prems row by simp_all
  show ?case by (rule converse_rtranclp_into_rtranclp[OF _ Cons.hyps[OF tail further state]])
    (rule prolog_call_supported_step[OF move ok Cons.prems(3)
      prolog_checked_stack_read[OF Cons.prems(3), THEN conjunct1]
      prolog_checked_stack_read[OF state, THEN conjunct1] shape program])
qed

end
