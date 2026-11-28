import Mathlib

/-!
# A127363: a(n) = Sum_{k=0..n} C(n,floor(k/2))*(-4)^(n-k).

Source: https://oeis.org/A127363
Credit: @Solfanbtc

`a(n) = Σ_{k=0}^{n} C(n, ⌊k/2⌋) (-4)^(n-k)` (offset 0). Checked with python: this reproduces %S,
and the recurrence below holds for `3 ≤ n < 300`.

Conjecture (R. J. Mathar, 2012, in the entry): for `n ≥ 3`,
`4n a(n) + (17n - 8) a(n-1) - 2(8n + 1) a(n-2) - 68(n - 2) a(n-3) = 0`.
-/

namespace OMA.S_oeis_a127363

/-- A127363. -/
def a (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), (n.choose (k / 2) : ℤ) * (-4) ^ (n - k)

/-- Mathar's recurrence. -/
theorem main : ∀ n : ℕ, 3 ≤ n →
    4 * (n : ℤ) * a n + (17 * (n : ℤ) - 8) * a (n - 1) + 2 * (-8 * (n : ℤ) - 1) * a (n - 2) +
      68 * (-(n : ℤ) + 2) * a (n - 3) = 0 := by
  sorry

end OMA.S_oeis_a127363
