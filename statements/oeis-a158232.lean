import Mathlib

/-!
# A158232: Numbers which yield primes when "13" is prefixed or appended: N natural number is a member of the sequence, if P="13N" (prefixed 13) and A="N13" (appended 13) are prime.

Source: https://oeis.org/A158232
Credit: @Solfanbtc

Claims (entry comments), stated together:
* the sequence is infinite ("sequences of this type are infinite");
* infinitely many primes are terms of the sequence.
(The second implies the first; both are stated as in the entry.)

Definition (the name's formal part): N ≥ 1 is a term when both decimal concatenations "13N" and
"N13" are prime ("prefixed or appended" in the title, but "and" in the definition, which matches
the data). In numbers: 13·10^d + N and 100·N + 13, where d is the number of decimal digits of N.
A python check reproduces the 18 listed terms and the prime terms 19, 61, 103, ..., 1213. The
entry's list of the first 20 prime terms omits 1231 and 1321, which also qualify; this does not
affect the claims.
-/

namespace OMA.S_oeis_a158232

/-- N is a term: "13N" and "N13" are both prime. -/
def IsTerm (N : ℕ) : Prop :=
  1 ≤ N ∧ (13 * 10 ^ (Nat.digits 10 N).length + N).Prime ∧ (100 * N + 13).Prime

theorem main : {N : ℕ | IsTerm N}.Infinite ∧ {N : ℕ | IsTerm N ∧ N.Prime}.Infinite := by
  sorry

end OMA.S_oeis_a158232
