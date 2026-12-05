theory Prolog_Arithmetic_Spec
  imports Prolog_Binary64_Spec "HOL-Library.Discrete_Functions"
begin

definition prolog_magnitude_exponent :: "int \<Rightarrow> int \<Rightarrow> int" where
  "prolog_magnitude_exponent n d =
    (let estimate = int (floor_log (nat n)) - int (floor_log (nat d));
         below = (if 0 \<le> estimate then n < d * 2^(nat estimate) else n * 2^(nat (-estimate)) < d)
     in estimate - (if below then 1 else 0))"

definition prolog_round_significand :: "int \<Rightarrow> int \<Rightarrow> int" where
  "prolog_round_significand n d =
    (let q = n div d; r = n mod d in
     if 2*r < d \<or> (2*r = d \<and> even q) then q else q+1)"

definition prolog_pack :: "nat \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> nat option" where
  "prolog_pack sign scale q =
    (let carry = (q = 2^53);
         exponent = nat (scale + 1075 + (if carry then 1 else 0));
         trailing = (if carry then 0 else q - 2^52)
     in if q < 2^52 then Some (sign + q)
        else if exponent < 2047 then Some (sign + exponent * 2^52 + trailing)
        else None)"

definition prolog_round_fraction :: "bool \<Rightarrow> int \<Rightarrow> int \<Rightarrow> nat option" where
  "prolog_round_fraction negative_zero numerator denominator =
    (if denominator = 0 then None else
     let negative = (if numerator = 0 then negative_zero else (numerator < 0) \<noteq> (denominator < 0));
         sign = (if negative then (2::nat)^63 else 0);
         n = abs numerator; d = abs denominator;
         exponent = prolog_magnitude_exponent n d;
         scale = max (exponent - 52) (-1074);
         q = nat (prolog_round_significand (n * 2^(nat (-scale))) (d * 2^(nat scale)))
     in if numerator = 0 \<or> exponent < -1075 then Some sign
        else if 1023 < exponent \<or> 2^53 < q then None
        else prolog_pack sign scale q)"

fun prolog_scalar_bits where
  "prolog_scalar_bits (PrologInteger n) = prolog_round_fraction False n 1"
| "prolog_scalar_bits (PrologBinary64 b) =
    (case prolog_binary64_fraction b of None \<Rightarrow> None | Some _ \<Rightarrow> Some b)"

datatype prolog_operator = PrologAdd | PrologSubtract | PrologMultiply | PrologDivide

fun prolog_float_result where
  "prolog_float_result PrologAdd sx sy (n,d) (m,e) = prolog_round_fraction (sx \<and> sy) (n*e + m*d) (d*e)"
| "prolog_float_result PrologSubtract sx sy (n,d) (m,e) = prolog_round_fraction (sx \<and> \<not>sy) (n*e - m*d) (d*e)"
| "prolog_float_result PrologMultiply sx sy (n,d) (m,e) = prolog_round_fraction (sx \<noteq> sy) (n*m) (d*e)"
| "prolog_float_result PrologDivide sx sy (n,d) (m,e) = prolog_round_fraction (sx \<noteq> sy) (n*e) (d*m)"

definition prolog_floating where
  "prolog_floating opr a b =
    (case (prolog_scalar_bits a, prolog_scalar_bits b) of (Some x, Some y) \<Rightarrow>
       (case (prolog_binary64_fraction x, prolog_binary64_fraction y) of (Some l, Some r) \<Rightarrow>
          map_option PrologBinary64 (prolog_float_result opr (2^63 \<le> x) (2^63 \<le> y) l r)
        | _ \<Rightarrow> None)
     | _ \<Rightarrow> None)"

fun prolog_arithmetic where
  "prolog_arithmetic PrologAdd (PrologInteger n) (PrologInteger m) = Some (PrologInteger (n+m))"
| "prolog_arithmetic PrologSubtract (PrologInteger n) (PrologInteger m) = Some (PrologInteger (n-m))"
| "prolog_arithmetic PrologMultiply (PrologInteger n) (PrologInteger m) = Some (PrologInteger (n*m))"
| "prolog_arithmetic opr a b = prolog_floating opr a b"

datatype prolog_expression = PrologLiteral prolog_scalar
  | PrologBinary prolog_operator prolog_expression prolog_expression

fun prolog_evaluate where
  "prolog_evaluate (PrologLiteral v) = (case prolog_scalar_ratio v of None \<Rightarrow> None | Some _ \<Rightarrow> Some v)"
| "prolog_evaluate (PrologBinary opr a b) =
    (case (prolog_evaluate a, prolog_evaluate b) of
       (Some x, Some y) \<Rightarrow> prolog_arithmetic opr x y | _ \<Rightarrow> None)"

end
