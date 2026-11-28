import Mathlib

/-!
# A104722: Self-convolution of repeated Catalan numbers.

Source: https://oeis.org/A104722
Credit: @Solfanbtc

The repeated Catalan numbers are `b(n) = C(floor(n/2))`: `1, 1, 1, 1, 2, 2, 5, 5, 14, ...`
(the formula in the entry, `b(n) = C((n-1)/2)` for odd `n` and `C(n/2)` for even `n`).
`a(n) = Sum_{k=0..n} b(k) b(n-k)` (offset 0), with g.f. `(1+x)^2 c(x^2)^2`.

Conjecture (R. J. Mathar, Nov 09 2012):
`(n+4) a(n) + (n+1) a(n-1) - 4(n+1) a(n-2) + 4(2-n) a(n-3) = 0`.

Range (minimal fix): the recurrence fails at `n = 3`, the first `n` where all indices are
nonnegative: `7*4 + 4*3 - 16*2 - 4*1 = 4 ≠ 0`. A python check shows that it holds for every
`4 ≤ n ≤ 34` (all terms of %S, %T, %U), so it is stated for `n ≥ 4`. The definition below
reproduces all listed terms.
-/

namespace OMA.S_oeis_a104722

/-- Repeated Catalan numbers `b(n) = C(floor(n/2))`. -/
def b (n : ℕ) : ℕ := catalan (n / 2)

/-- `a(n) = Sum_{k=0..n} b(k) b(n-k)`. -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), b k * b (n - k)

/-- Mathar's recurrence, for `n ≥ 4`. -/
theorem main : ∀ n : ℕ, 4 ≤ n →
    ((n : ℤ) + 4) * a n + ((n : ℤ) + 1) * a (n - 1) - 4 * ((n : ℤ) + 1) * a (n - 2)
      + 4 * (2 - (n : ℤ)) * a (n - 3) = 0 := by
  sorry

end OMA.S_oeis_a104722
