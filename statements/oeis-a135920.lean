import Mathlib

/-!
# A135920: O.g.f.: A(x) = Sum_{n>=0} x^n / Product_{k=0..n} (1 - k^2*x).

Source: https://oeis.org/A135920
Credit: @Solfanbtc

`a(m) = [x^m] Σ_{n ≥ 0} x^n / Π_{k=0}^{n} (1 - k²x)` (offset 0): 1, 1, 2, 7, 37, 264, ... Only the
summands with `n ≤ m` contribute to `[x^m]`, so the sum is truncated there. Each product has
constant term 1 and is inverted in `ℚ⟦x⟧`.

A369527: `B(0, k) = 1`, `B(n, k) = (k+1)² B(n-1, k) + B(n-1, k+1)`.
A369595: `C(0, k) = 1`, `C(n, k) = C(n-1, k+2) + Σ_{j=0}^{k} binomial(k, j) C(n-1, j)`.

Conjecture (M. Kurkov, Apr 25 2024, OEIS %F): `a(n) = A369527(n-1, 0) = A369595(n-1, 0)` for
`n > 0` (with `a(0) = 1`). Checked in Python for `1 ≤ n < 14`. `B(n, 0)` and `C(n, 0)` for `n < 6` were checked in Lean
(`decide`): 1, 2, 7, 37, 264, 2433.
-/

namespace OMA.S_oeis_a135920

open PowerSeries

/-- A135920(m). -/
noncomputable def a (m : ℕ) : ℚ :=
  coeff m (∑ n ∈ Finset.range (m + 1),
    X ^ n * (∏ k ∈ Finset.range (n + 1), (1 - ((k : ℚ) ^ 2) • X : PowerSeries ℚ))⁻¹)

/-- The array A369527. -/
def B : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, k => (k + 1) ^ 2 * B n k + B n (k + 1)

/-- The array A369595. -/
def C : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, k => C n (k + 2) + ∑ j ∈ Finset.range (k + 1), k.choose j * C n j

theorem main : ∀ n : ℕ, 1 ≤ n → a n = B (n - 1) 0 ∧ a n = C (n - 1) 0 := by
  sorry

end OMA.S_oeis_a135920
