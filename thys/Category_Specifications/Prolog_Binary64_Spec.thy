theory Prolog_Binary64_Spec
  imports Main
begin

text \<open>Exact numeric observations for the iso-rational-libraries-v1 Prolog profile.
Both signed zeros have numeric value zero. The original bits retain their sign.\<close>

definition prolog_binary64_fraction :: "nat \<Rightarrow> (int \<times> int) option" where
  "prolog_binary64_fraction bits =
    (let exponent = bits div 2^52 mod 2048;
         trailing = bits mod 2^52;
         mantissa = (if exponent = 0 then trailing else 2^52 + trailing);
         power = (if exponent = 0 then -1074 else int exponent - 1075);
         sign = (if bits div 2^63 = 0 then 1 else -1)
     in if bits < 2^64 \<and> exponent < 2047
        then Some (sign * int mantissa * 2^(nat power), 2^(nat (-power)))
        else None)"

definition prolog_nearest_even :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "prolog_nearest_even n d rounded \<longleftrightarrow>
    0 < d \<and> (\<forall>k. abs (n - d * rounded) \<le> abs (n - d * k)) \<and>
    (2 * (n mod d) = d \<longrightarrow> even rounded)"

datatype prolog_scalar = PrologInteger int | PrologBinary64 nat

fun prolog_scalar_ratio where
  "prolog_scalar_ratio (PrologInteger n) = Some (n, 1::int)"
| "prolog_scalar_ratio (PrologBinary64 bits) = prolog_binary64_fraction bits"

datatype prolog_comparison = PrologLess | PrologGreater | PrologLessEqual
  | PrologGreaterEqual | PrologEqual | PrologNotEqual

definition prolog_numeric_compare where
  "prolog_numeric_compare cmp left right =
    (case (prolog_scalar_ratio left, prolog_scalar_ratio right) of
       (Some (n,d), Some (m,e)) \<Rightarrow> Some (case cmp of
          PrologLess \<Rightarrow> n*e < m*d | PrologGreater \<Rightarrow> m*d < n*e
        | PrologLessEqual \<Rightarrow> n*e \<le> m*d | PrologGreaterEqual \<Rightarrow> m*d \<le> n*e
        | PrologEqual \<Rightarrow> n*e = m*d | PrologNotEqual \<Rightarrow> n*e \<noteq> m*d)
     | _ \<Rightarrow> None)"

end
