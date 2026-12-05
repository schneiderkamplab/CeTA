theory Prolog_Comparison_Dispatch
  imports "Category_Specifications.Prolog_Binary64_Spec" "Category_LP_Library.LP_Prolog_Integer_Builtins"
begin

fun prolog_comparison_name where
  "prolog_comparison_name PrologLess = ''2:<''"
| "prolog_comparison_name PrologGreater = ''2:>''"
| "prolog_comparison_name PrologLessEqual = ''2:=<''"
| "prolog_comparison_name PrologGreaterEqual = ''2:>=''"
| "prolog_comparison_name PrologEqual = ''2:=:=''"
| "prolog_comparison_name PrologNotEqual = map char_of_nat [50,58,61,92,61]"

fun prolog_integer_comparison_dispatch where
  "prolog_integer_comparison_dispatch PrologLess = (LPPIntLess,False)"
| "prolog_integer_comparison_dispatch PrologGreater = (LPPIntLess,True)"
| "prolog_integer_comparison_dispatch PrologLessEqual = (LPPIntLessEqual,False)"
| "prolog_integer_comparison_dispatch PrologGreaterEqual = (LPPIntLessEqual,True)"
| "prolog_integer_comparison_dispatch PrologEqual = (LPPIntEqual,False)"
| "prolog_integer_comparison_dispatch PrologNotEqual = (LPPIntNotEqual,False)"

end
