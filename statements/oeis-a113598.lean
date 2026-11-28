import Mathlib

/-!
# A113598: Least n-digit prime whose digit permutations yield at least n distinct primes, or 0 if no such prime exists.

Source: https://oeis.org/A113598
Credit: @Solfanbtc

For an `n`-digit prime `p`, the digit permutations of `p` are all rearrangements of its `n`
decimal digits, read as numbers. Leading zeros are allowed and simply drop out of the value
(R. J. Mathar's comment: for 10007 the permutations 00107, 00017, 00071, ... count, giving the
primes 107, 17, 71). `a(n)` is the least `n`-digit prime for which at least `n` distinct primes
arise this way, or 0 if there is none.

Conjecture (entry comment): no term is zero, i.e. for every `n ≥ 1` some `n`-digit prime has at
least `n` distinct primes among its digit permutations.

Digits are taken from `Nat.digits 10 p` (little-endian), whose length is the number of digits
of `p`. Permuting that list and reading it with `Nat.ofDigits 10` gives the same set of values
as permuting the usual decimal string. A python check reproduces `a(1), ..., a(7)`.
-/

namespace OMA.S_oeis_a113598

/-- The distinct primes among the values of the digit permutations of `p`. -/
def permPrimes (p : ℕ) : Finset ℕ :=
  (((Nat.digits 10 p).permutations.map (Nat.ofDigits 10)).filter Nat.Prime).toFinset

/-- Conjecture: for every `n ≥ 1` there is an `n`-digit prime with at least `n` distinct primes
among its digit permutations (so no term of A113598 is zero). -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = n ∧
    n ≤ (permPrimes p).card := by
  sorry

end OMA.S_oeis_a113598
