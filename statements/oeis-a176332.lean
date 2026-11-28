import Mathlib

/-!
# A176332: Row sums of triangle A176331.

Source: https://oeis.org/A176332
Credit: @Solfanbtc

A176331 is the triangle `T(n, k) = Σ_{j=0..n} C(j, n-k) C(j, k) (-1)^(n-j)`, and A176332 its row
sums: `a(n) = Σ_{k=0..n} Σ_{j=0..n} C(j, n-k) C(j, k) (-1)^(n-j)` (offset 0):
1, 2, 5, 16, 56, 202, 741, 2752, ...

Conjecture (R. J. Mathar, Nov 24 2012, OEIS A176332):
`6n a(n) + 2(-17n+10) a(n-1) + (47n-60) a(n-2) + 10(-3n+5) a(n-3) + 4(2n-5) a(n-4) = 0`,
for `n ≥ 4` (the least `n` for which all terms are defined). Python3: it holds for `4 ≤ n < 200`.
-/

namespace OMA.S_oeis_a176332

/-- A176332(n). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
    ((j.choose (n - k) * j.choose k : ℕ) : ℤ) * (-1) ^ (n - j)

/-- Mathar's recurrence. -/
theorem main : ∀ n : ℕ, 4 ≤ n →
    6 * (n : ℤ) * a n + 2 * (-17 * (n : ℤ) + 10) * a (n - 1) + (47 * (n : ℤ) - 60) * a (n - 2)
      + 10 * (-3 * (n : ℤ) + 5) * a (n - 3) + 4 * (2 * (n : ℤ) - 5) * a (n - 4) = 0 := by
  sorry

end OMA.S_oeis_a176332
