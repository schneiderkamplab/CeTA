theory Prolog_Archived_Backtracking
  imports Prolog_Head_Conflict
begin

text \<open>Each lemma records the arguments of a pending call and the head at its selected clause index. The name gives the CPF document SHA-256 and the zero-based step position within its trace.\<close>

lemma backtrack_004a0bc70968e315b3fc14b42ae18fe53ca5cda4bd4032dcee4c58c430549b1e_1:
  "prolog_check_head_conflict [(SFun (LogicUser (''0:prolog_data_0070726f6c6f672e696e74656765723a31'',0::nat)) []),(SFun (LogicUser (''0:prolog_data_0070726f6c6f672e666c6f61743a34333530303030303030303030303030'',0::nat)) []),(SFun (LogicUser (''0:prolog_data_0070726f6c6f672e696e74656765723a31'',0::nat)) []),(SVar ''$$$$$$$$V'')] [(SFun (LogicUser (''0:prolog_data_0070726f6c6f672e696e74656765723a30'',0::nat)) []),(SVar ''N''),(SVar ''A''),(SFun (LogicUser (''0:prolog_data_0070726f6c6f672e696e74656765723a30'',0::nat)) [])]"
  by (simp add: prolog_check_head_conflict_def Let_def upt_rec numeral_eq_Suc)

lemma backtrack_0b39f31cc3b6aec05e1f33553d7fec8fa879a644b280cadcb356bc2020fba0bd_1:
  "prolog_check_head_conflict [(SFun (LogicUser (''0:prolog_data_0070726f6c6f672e666c6f61743a34333430303030303030303030303030'',0::nat)) []),(SFun (LogicUser (''0:prolog_data_0070726f6c6f672e666c6f61743a34333530303030303030303030303030'',0::nat)) []),(SFun (LogicUser (''0:prolog_data_0070726f6c6f672e666c6f61743a34333530303030303030303030303030'',0::nat)) [])] [(SVar ''I''),(SVar ''J''),(SVar ''I'')]"
  by (simp add: prolog_check_head_conflict_def Let_def upt_rec numeral_eq_Suc)

lemma backtrack_1ec4f33125a82a533af51f5c0e52c4b2e213b86828910e460f74d449ab20c1c2_1:
  "prolog_check_head_conflict [(SVar ''query_0''),(SFun (LogicUser (''0:prolog_data_0070726f6c6f672e666c6f61743a34333530303030303030303030303030'',0::nat)) []),(SFun (LogicUser (''0:prolog_data_0070726f6c6f672e666c6f61743a34333530303030303030303030303030'',0::nat)) [])] [(SFun (LogicUser (''2:prolog_data_2e'',2::nat)) [(SVar ''X''),(SVar ''XS'')]),(SFun (LogicUser (''0:prolog_data_0070726f6c6f672e696e74656765723a30'',0::nat)) []),(SVar ''Res'')]"
  by (simp add: prolog_check_head_conflict_def Let_def upt_rec numeral_eq_Suc)

lemma backtrack_301a5327608a505232690b6c48a8d6293eacc5de83df6775d2eb06176a3dbbf1_1:
  "prolog_check_head_conflict [(SFun (LogicUser (''0:prolog_data_0070726f6c6f672e666c6f61743a34333430303030303030303030303030'',0::nat)) []),(SFun (LogicUser (''0:prolog_data_0070726f6c6f672e666c6f61743a34333530303030303030303030303030'',0::nat)) []),(SVar ''query_2'')] [(SVar ''I''),(SVar ''I''),(SFun (LogicUser (''2:prolog_data_2e'',2::nat)) [(SVar ''I''),(SFun (LogicUser (''0:prolog_data_5b5d'',0::nat)) [])])]"
  by (simp add: prolog_check_head_conflict_def Let_def upt_rec numeral_eq_Suc)

lemma backtrack_582b8d68e0172053b236929929af69806b37decc27a7da196c11938970f880ed_1:
  "prolog_check_head_conflict [(SFun (LogicUser (''0:prolog_data_0070726f6c6f672e696e74656765723a30'',0::nat)) []),(SVar ''query_1''),(SFun (LogicUser (''0:prolog_data_0070726f6c6f672e666c6f61743a63333530303030303030303030303030'',0::nat)) []),(SFun (LogicUser (''0:prolog_data_0070726f6c6f672e666c6f61743a34333530303030303030303030303030'',0::nat)) [])] [(SVar ''M''),(SVar ''Phi''),(SVar ''M''),(SVar ''Phi'')]"
  by (simp add: prolog_check_head_conflict_def Let_def upt_rec numeral_eq_Suc)

lemma backtrack_582b8d68e0172053b236929929af69806b37decc27a7da196c11938970f880ed_7:
  "prolog_check_head_conflict [(SFun (LogicUser (''0:prolog_data_0070726f6c6f672e666c6f61743a63333530303030303030303030303030'',0::nat)) []),(SFun (LogicUser (''0:prolog_data_0070726f6c6f672e696e74656765723a30'',0::nat)) []),(SFun (LogicUser (''0:prolog_data_0070726f6c6f672e696e74656765723a31'',0::nat)) [])] [(SVar ''X''),(SFun (LogicUser (''0:prolog_data_0070726f6c6f672e696e74656765723a30'',0::nat)) []),(SVar ''X'')]"
  by (simp add: prolog_check_head_conflict_def Let_def upt_rec numeral_eq_Suc)

lemma backtrack_79b7452d1f4d7eecba30825413ce759c6f1f1eef528adfd7a863d052692160eb_1:
  "prolog_check_head_conflict [(SFun (LogicUser (''0:prolog_data_0070726f6c6f672e666c6f61743a34333530303030303030303030303030'',0::nat)) [])] [(SFun (LogicUser (''0:prolog_data_0070726f6c6f672e696e74656765723a31'',0::nat)) [])]"
  by (simp add: prolog_check_head_conflict_def Let_def upt_rec numeral_eq_Suc)

lemma backtrack_79b7452d1f4d7eecba30825413ce759c6f1f1eef528adfd7a863d052692160eb_6:
  "prolog_check_head_conflict [(SFun (LogicUser (''0:prolog_data_0070726f6c6f672e666c6f61743a34333530303030303030303030303030'',0::nat)) [])] [(SFun (LogicUser (''0:prolog_data_0070726f6c6f672e696e74656765723a30'',0::nat)) [])]"
  by (simp add: prolog_check_head_conflict_def Let_def upt_rec numeral_eq_Suc)

lemma backtrack_dec3b1f7b0d7094298ad4e0ff89ee09c04ad311bbbcfcbaf8738033e04ca7885_1:
  "prolog_check_head_conflict [(SVar ''query_0''),(SFun (LogicUser (''0:prolog_data_0070726f6c6f672e666c6f61743a34333530303030303030303030303030'',0::nat)) []),(SFun (LogicUser (''0:prolog_data_0070726f6c6f672e666c6f61743a34333530303030303030303030303030'',0::nat)) [])] [(SFun (LogicUser (''2:prolog_data_2e'',2::nat)) [(SVar ''X''),(SVar ''XS'')]),(SFun (LogicUser (''0:prolog_data_0070726f6c6f672e696e74656765723a30'',0::nat)) []),(SVar ''Res'')]"
  by (simp add: prolog_check_head_conflict_def Let_def upt_rec numeral_eq_Suc)

end
