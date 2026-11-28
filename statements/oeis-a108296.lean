import Mathlib

/-!
# A108296: Diagonal sums of the number triangle associated to A086617.

Source: https://oeis.org/A108296
Credit: @Solfanbtc

The triangle associated to A086617 is `T(n, k) = Σ_{j=0}^{n-k} C(n-k, j) C(k, j) Cat(j)`
(`k ≤ n`, `Cat` = Catalan numbers A000108), and `a(n) = Σ_{k=0}^{⌊n/2⌋} T(n-k, k)` (offset 0),
i.e. `a(n) = Σ_{k ≤ n/2} Σ_{j ≤ n-2k} C(n-2k, j) C(k, j) Cat(j)` as in the entry's formula.
Checked with python: this reproduces every term of %S, %T, %U (`a(0..34)`), and the recurrence
below holds for `5 ≤ n < 300`.

Conjecture (R. J. Mathar, 2012, in the entry): for `n ≥ 5`,
`(n+3) a(n) - (n+2) a(n-1) - 2(n+1) a(n-2) + 2(3-n) a(n-3) + (n+1) a(n-4) + 3(n-2) a(n-5) = 0`.
-/

namespace OMA.S_oeis_a108296

/-- The triangle associated to A086617. -/
def T (n k : ℕ) : ℕ := ∑ j ∈ Finset.range (n - k + 1), (n - k).choose j * k.choose j * catalan j

/-- A108296: diagonal sums of `T`. -/
def a (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n / 2 + 1), (T (n - k) k : ℤ)

/-- Mathar's recurrence. -/
theorem main : ∀ n : ℕ, 5 ≤ n →
    ((n : ℤ) + 3) * a n + (-(n : ℤ) - 2) * a (n - 1) + 2 * (-(n : ℤ) - 1) * a (n - 2) +
      2 * (-(n : ℤ) + 3) * a (n - 3) + ((n : ℤ) + 1) * a (n - 4) +
      3 * ((n : ℤ) - 2) * a (n - 5) = 0 := by
  sorry

end OMA.S_oeis_a108296
