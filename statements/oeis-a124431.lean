import Mathlib

/-!
# A124431: a(n) = Sum_{k=0..n} 2^k*C([(n+k)/2],k)*C([(n+k+1)/2],k) where [x]=floor(x).

Source: https://oeis.org/A124431
Credit: @Solfanbtc

`a(n) = ∑_{k=0}^{n} 2^k C(⌊(n+k)/2⌋, k) C(⌊(n+k+1)/2⌋, k)` (offset 0): 1, 3, 9, 29, 97, ...
(python3 reproduces the 25 listed terms).

Conjecture (R. J. Mathar, in the entry, stated twice, in 2012 and 2016, with the same
coefficients): for `n ≥ 4`,
`(n+1) a(n) - 2(2n+1) a(n-1) + 2(n-1) a(n-2) + 2(5-2n) a(n-3) + (n-3) a(n-4) = 0`.
python3: true for `4 ≤ n < 400`.
-/

namespace OMA.S_oeis_a124431

/-- A124431(n). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    2 ^ k * (Nat.choose ((n + k) / 2) k : ℤ) * (Nat.choose ((n + k + 1) / 2) k : ℤ)

/-- Mathar's conjectured recurrence. -/
theorem main : ∀ n : ℕ, 4 ≤ n →
    ((n : ℤ) + 1) * a n - 2 * (2 * (n : ℤ) + 1) * a (n - 1) + 2 * ((n : ℤ) - 1) * a (n - 2) +
      2 * (5 - 2 * (n : ℤ)) * a (n - 3) + ((n : ℤ) - 3) * a (n - 4) = 0 := by
  sorry

end OMA.S_oeis_a124431
