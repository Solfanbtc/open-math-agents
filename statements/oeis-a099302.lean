import Mathlib

/-!
# A099302: Number of integer solutions to x' = n, where x' is the arithmetic derivative of x.

Source: https://oeis.org/A099302
Credit: @Solfanbtc

`x'` is the arithmetic derivative (A003415): `0' = 1' = 0`, `p' = 1` for primes,
`(ab)' = a'b + ab'`; for `x = ∏ pᵢ^{eᵢ}`, `x' = ∑ eᵢ · x / pᵢ`. `a(n)` (offset 2) is the number
of solutions `x` of `x' = n`. For `n ≥ 2` only positive `x` can be solutions (`(-x)' = -x'` for
negative integers, and `0' = 1' = 0`), and every solution satisfies `x ≤ n²/4` (A002620),
so `a(n)` is finite.

Conjecture (T. D. Noe, in the entry): there are only finitely many even numbers having a given
number of solutions, i.e. for every `m`, the set of even `n ≥ 2` with `a(n) = m` is finite
(explored in A189561, A189562).
Solution counts use `Set.encard`. Checked with `#eval`: `a(2..30)` agree with %S.
-/

namespace OMA.S_oeis_a099302

/-- The arithmetic derivative of `x ∈ ℕ` (`0' = 1' = 0`). -/
def arithDeriv (x : ℕ) : ℕ := ∑ p ∈ x.primeFactors, x.factorization p * (x / p)

/-- For each `m`, only finitely many even `n ≥ 2` have exactly `m` solutions of `x' = n`. -/
theorem main : ∀ m : ℕ,
    {n : ℕ | 2 ≤ n ∧ Even n ∧ {x : ℕ | arithDeriv x = n}.encard = (m : ℕ∞)}.Finite := by
  sorry

end OMA.S_oeis_a099302
