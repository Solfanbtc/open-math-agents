import Mathlib

/-!
# A115399: Expansion of c(x^2-x^3), c(x) the g.f. of A000108.

Source: https://oeis.org/A115399
Credit: @Solfanbtc

A115399 (offset 0), by the formula of the entry:
`a(n) = ∑_{k=0}^{⌊n/2⌋} (-1)^(n-k) C(k) binomial(k, n-2k)`, `C(k)` the Catalan numbers
(Mathlib's `catalan`). Data: 1, 0, -1, 1, 2, -4, -3, 15, -1, -51, ... (python3: the formula
reproduces all 38 listed terms). Note: the listed data is the expansion of `c(x^3 - x^2)`; the
expansion of `c(x^2 - x^3)` named in the title is 1, 0, 1, -1, 2, -4, 7, ... (the two differ by
the sign `(-1)^k`). `a` below is the formula, which is what the data and the conjecture are about.

Conjecture (R. J. Mathar, 2015, in the entry): for `n ≥ 4`,
`(n+2) a(n) - (n+2) a(n-1) + 4(n-1) a(n-2) + 2(-4n+7) a(n-3) + 2(2n-5) a(n-4) = 0`.
python3: true for `4 ≤ n < 400`.
-/

namespace OMA.S_oeis_a115399

/-- A115399(n). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n / 2 + 1), (-1) ^ (n - k) * (catalan k : ℤ) * (Nat.choose k (n - 2 * k) : ℤ)

/-- Mathar's conjectured recurrence. -/
theorem main : ∀ n : ℕ, 4 ≤ n →
    ((n : ℤ) + 2) * a n + (-(n : ℤ) - 2) * a (n - 1) + 4 * ((n : ℤ) - 1) * a (n - 2) +
      2 * (-4 * (n : ℤ) + 7) * a (n - 3) + 2 * (2 * (n : ℤ) - 5) * a (n - 4) = 0 := by
  sorry

end OMA.S_oeis_a115399
