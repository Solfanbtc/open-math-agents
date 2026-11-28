import Mathlib

/-!
# A126717: Least odd k such that k*2^n-1 is prime.

Source: https://oeis.org/A126717
Credit: @Solfanbtc

`a(n)` (offset 0) is the least odd `k` such that `k 2^n - 1` is prime. It exists for every `n`:
these are the primes `≡ 2^n - 1 (mod 2^(n+1))` (Dirichlet), and `a(n) << 19^n` by Xylouris'
form of Linnik's theorem (entry).

Conjecture (Thomas Ordowski, Oct 15 2014): `a(n) = O(n log n)`.

Since `a(n)` is the least admissible `k`, `a(n) ≤ C n log n` iff some odd `k ≤ C n log n`
makes `k 2^n - 1` prime. Big-O allows enlarging `C` to absorb finitely many `n`, so the
conjecture is: there is a constant `C` such that, for every `n ≥ 2` (where `n log n > 0`),
some odd `k ≤ C n log n` makes `k 2^n - 1` prime. This avoids any default value of an infimum.
-/

namespace OMA.S_oeis_a126717

/-- Ordowski's conjecture: `a(n) = O(n log n)`. -/
theorem main : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
    ∃ k : ℕ, Odd k ∧ (k : ℝ) ≤ C * n * Real.log n ∧ (k * 2 ^ n - 1).Prime := by
  sorry

end OMA.S_oeis_a126717
