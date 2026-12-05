theory Prolog_Checked_Trace
  imports Prolog_Ranked_Stack Prolog_Scope_Replay "Category_LP_Library.LP_Prolog_Binary64_NO_Code"
begin

abbreviation prolog_ordinary_action where
  "prolog_ordinary_action a \<equiv> LPPMBase (LPPGIBase (LPPIOrdinary (LPPNOOrdinary a)))"

inductive prolog_trace_row for P where
  ordinary: "logic_runtime_state_correct snd (prolog_ranked_stack s) \<Longrightarrow>
    prolog_ordinary (\<lambda>p. p \<in> lpp_builtin_signature) (cut_rank_program (cut_program_back P)) (prolog_ranked_stack s) \<Longrightarrow>
    prolog_trace_row P s (prolog_ordinary_action a)"
| assign: "prolog_trace_row P (LPCGoals (LPCAtom (Fun (LPCUser f) [a,b])#gs)#es) (LPPMIs expr)"
| compare: "prolog_trace_row P (LPCGoals (LPCAtom (Fun (LPCUser f) [a,b])#gs)#es) (LPPMCompare l r held)"

lemma prolog_checked_row:
  assumes checked: "lpp_machine_no_step fuel P s action t" and row: "prolog_trace_row P s action"
    and program: "logic_cut_problem snd (cut_rank_program (cut_program_back P)) q modes" and shape: "cut_program_shape P"
    and src: "prolog_stack_image s hs" and tgt: "prolog_stack_image t ht"
  shows "prolog_execution_step snd (\<lambda>p. p \<in> lpp_builtin_signature) prolog_ranked_signature
    (cut_rank_program (cut_program_back P)) hs ht"
  using row checked src tgt
proof cases
  case (ordinary a)
  then have "lpc_no_step fuel P s a t" using checked by simp
  from prolog_ordinary_stack_step[OF this shape program src tgt] ordinary src show ?thesis
    by (simp only: prolog_stack_image_ranked[OF src]; blast)
next
  case (assign f a b gs es expr)
  then show ?thesis using prolog_assignment_stack_step checked src tgt
    by (metis prolog_stack_image_ranked prolog_execution_step.numeric)
next
  case (compare f a b gs es l r held)
  then show ?thesis using prolog_comparison_stack_step checked src tgt
    by (metis prolog_stack_image_ranked prolog_execution_step.numeric)
qed

fun prolog_trace_rows where
  "prolog_trace_rows P s [] = True"
| "prolog_trace_rows P s ((a,t)#rest) = (prolog_trace_row P s a \<and>
    (\<exists>ht. prolog_stack_image t ht) \<and> prolog_trace_rows P t rest)"

lemma prolog_checked_public_trace:
  assumes checked: "lpp_checked_builtin_trace (lpp_machine_no_step fuel P) s steps t"
    and rows: "prolog_trace_rows P s steps" and src: "prolog_stack_image s hs"
    and program: "logic_cut_problem snd (cut_rank_program (cut_program_back P)) q modes" and shape: "cut_program_shape P"
  shows "prolog_public_trace (prolog_execution_step snd (\<lambda>p. p \<in> lpp_builtin_signature) prolog_ranked_signature
    (cut_rank_program (cut_program_back P))) hs (map (\<lambda>row. prolog_ranked_stack (snd row)) steps) (prolog_ranked_stack t)"
  using checked rows src
proof (induct steps arbitrary: s hs)
  case Nil then show ?case using prolog_stack_image_ranked[OF Nil.prems(3)] by simp
next
  case (Cons row rest)
  obtain a u where row: "row=(a,u)" by (cases row) simp
  obtain hu where hu: "prolog_stack_image u hu" using Cons.prems row by auto
  note move = prolog_checked_row[where q=q and modes=modes, OF _ _ program shape Cons.prems(3) hu]
  show ?case using Cons.prems Cons.hyps[of u hu] hu move prolog_stack_image_ranked[OF hu]
    by (simp add: row; blast)
qed

end
