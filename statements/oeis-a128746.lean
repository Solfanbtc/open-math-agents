import Mathlib

/-!
# A128746: Height of the last peak summed over all skew Dyck paths of semilength n.

Source: https://oeis.org/A128746
Credit: @Solfanbtc

The entry gives the generating function (E. Deutsch, OEIS %F, and the Maple/Mathematica/PARI
programs): `Σ_{n ≥ 1} a(n) z^n = 2z(1 + z + √(1-6z+5z²)) / (1 - 3z + √(1-6z+5z²))²`. We use it as
the definition of `a(n) = [z^n]` of this series, rather than the count over skew Dyck paths.
Here `√(1-6z+5z²)` is the power series `S` over `ℚ` with constant term 1 and `S² = 1 - 6z + 5z²`.
The denominator has constant term 4, so it is invertible. Recomputed in Python with exact
rationals: `[z^0] = 0` and `a(1..7) = 1, 5, 22, 94, 401, 1723, 7475`, matching the data.

Conjecture (R. J. Mathar, Aug 08 2015, OEIS %F):
`-(n+2)(n-1) a(n) + (6n² - 3n + 2) a(n-1) - 5n(n-2) a(n-2) = 0`. With offset 1 every index is
`≥ 1` for `n ≥ 3`, and it is stated there. In Python it holds for `2 ≤ n < 40`.
-/

namespace OMA.S_oeis_a128746

open PowerSeries

/-- `a(n) = [z^n] 2z(1 + z + S) / (1 - 3z + S)²`, given `S = √(1 - 6z + 5z²)`. -/
noncomputable def a (S : PowerSeries ℚ) (n : ℕ) : ℚ :=
  coeff n (2 * X * (1 + X + S) * ((1 - 3 * X + S) ^ 2)⁻¹)

theorem main : ∀ S : PowerSeries ℚ, constantCoeff S = 1 → S ^ 2 = 1 - 6 * X + 5 * X ^ 2 →
    ∀ n : ℕ, 3 ≤ n →
      -((n : ℚ) + 2) * ((n : ℚ) - 1) * a S n + (6 * (n : ℚ) ^ 2 - 3 * n + 2) * a S (n - 1)
        - 5 * (n : ℚ) * ((n : ℚ) - 2) * a S (n - 2) = 0 := by
  sorry

end OMA.S_oeis_a128746
