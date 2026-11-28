import Mathlib

/-!
# A135335: Number of Dyck paths of semilength n having no DDUU's starting at level 2.

Source: https://oeis.org/A135335
Credit: @Solfanbtc

The entry gives the generating function (E. Deutsch, OEIS %F, and the Maple program):
`Σ a(n) z^n = (1 - 2C + zC) / (2zC - Cz² - C - z)`, with `C = Σ_n Catalan(n) z^n`.
We use it as the definition of `a(n)` (offset 0), rather than the count of Dyck paths. The
denominator has constant term `-1`, so it is invertible in `ℚ⟦z⟧`. Recomputed in Python with
exact rationals: `a(0..11) = 1, 1, 2, 5, 13, 36, 106, 327, 1045, 3433, 11529, 39414`, matching the
data.

Conjecture (R. J. Mathar, Jun 17 2016, OEIS %F):
`n a(n) + (-7n+6) a(n-1) + 2(8n-9) a(n-2) + 6(-3n+4) a(n-3) + 3(3n-4) a(n-4)
+ 2(-2n+3) a(n-5) = 0`. Stated for `n ≥ 5`, where all indices are `≥ 0`; checked in Python for
`5 ≤ n < 40`.
-/

namespace OMA.S_oeis_a135335

open PowerSeries

/-- The Catalan generating function. -/
noncomputable def C : PowerSeries ℚ := PowerSeries.mk fun n => (catalan n : ℚ)

/-- `a(n) = [z^n] (1 - 2C + zC) / (2zC - Cz² - C - z)`. -/
noncomputable def a (n : ℕ) : ℚ :=
  coeff n ((1 - 2 * C + X * C) * (2 * X * C - C * X ^ 2 - C - X)⁻¹)

theorem main : ∀ n : ℕ, 5 ≤ n →
    (n : ℚ) * a n + (-7 * (n : ℚ) + 6) * a (n - 1) + 2 * (8 * (n : ℚ) - 9) * a (n - 2)
      + 6 * (-3 * (n : ℚ) + 4) * a (n - 3) + 3 * (3 * (n : ℚ) - 4) * a (n - 4)
      + 2 * (-2 * (n : ℚ) + 3) * a (n - 5) = 0 := by
  sorry

end OMA.S_oeis_a135335
