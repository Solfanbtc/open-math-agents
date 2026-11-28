import Mathlib

/-!
# A145040: Primes p such that 2^p-1 is prime and congruent to 31 mod 5!.

Source: https://oeis.org/A145040 (Artur Jasinski, 2008; conjecture by Jinyuan Wang,
Nov 24 2019; OEIS Foundation, CC BY-SA 4.0).
Credit: @Solfanbtc

Conjecture (OEIS): For n > 1, the Mersenne number M(n) = 2^n - 1 is in this sequence iff
5^M(n-1) == 1 (mod M(n)).

Formalization notes.
* The terms of the sequence are exponents p, not Mersenne numbers, so "M(n) is in this
  sequence" is read as "n is in this sequence", i.e. n is prime, M(n) = 2^n - 1 is prime and
  M(n) ≡ 31 (mod 5! = 120). This is the only reading under which the claim is not trivially
  false (no Mersenne number 2^n - 1 with n > 1 is itself a term, since a term p ≥ 5 would need
  p ≡ 1 (mod 4) and every M(n) with n ≥ 2 is ≡ 3 (mod 4)).
* M(n-1) = 2^(n-1) - 1, the congruence is `Nat.ModEq` modulo 2^n - 1, and the range n > 1 is
  the source's.
* The direction "⇒" is Wang's remark in the entry (Euler's criterion together with
  quadratic reciprocity); the open part is "⇐".
* A python check confirms the equivalence for 2 ≤ n ≤ 6000 against the known Mersenne
  exponents.
-/

namespace OMA.S_oeis_a145040

/-- n is a term of A145040. -/
def IsTerm (n : ℕ) : Prop := n.Prime ∧ (2 ^ n - 1).Prime ∧ (2 ^ n - 1) % 120 = 31

theorem main : ∀ n : ℕ, 1 < n →
    (IsTerm n ↔ 5 ^ (2 ^ (n - 1) - 1) ≡ 1 [MOD 2 ^ n - 1]) := by
  sorry

end OMA.S_oeis_a145040
