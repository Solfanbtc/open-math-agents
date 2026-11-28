import Mathlib

/-!
# A126180: Number of branches in all hex trees with n edges (n>=1).

Source: https://oeis.org/A126180
Credit: @Solfanbtc

The entry gives the generating function (E. Deutsch, OEIS %F, also the Maple program):
`G(z) = (1-3z)(2 - 9z + 5z² - (2-3z)√(1-6z+5z²)) / (2z² √(1-6z+5z²)) = Σ_{n ≥ 1} a(n) z^n`.
We use it as the definition of `a(n) = [z^n] G(z)`, rather than the combinatorial count of
branches in hex trees. Here `√(1-6z+5z²)` is the power series `S` over `ℚ` with constant term 1
and `S² = 1 - 6z + 5z²` (unique), so `a(n) = [z^(n+2)] (1-3z)(2-9z+5z²-(2-3z)S) S⁻¹ / 2`.
Recomputed in Python with exact rationals: `[z^0] G = 0` and `a(1..7) = 3, 11, 48, 224, 1071,
5169, 25053`, matching the data.

Conjecture (R. J. Mathar, Jun 17 2016, OEIS %F):
`-2(n+2)(239n-1252) a(n) + 21(220n²-997n-578) a(n-1) + (-12902n²+76676n-77157) a(n-2)
+ 15(n-3)(584n-2237) a(n-3) = 0`. With offset 1 every index is `≥ 1` for `n ≥ 4`, and it is
stated there. In Python it also holds for `n = 3` with `a(0) = 0`, and for all `n ≤ 37`.
-/

namespace OMA.S_oeis_a126180

open PowerSeries

/-- `a(n) = [z^n] G(z)`, given `S = √(1 - 6z + 5z²)`. -/
noncomputable def a (S : PowerSeries ℚ) (n : ℕ) : ℚ :=
  coeff (n + 2) ((1 - 3 * X) * (2 - 9 * X + 5 * X ^ 2 - (2 - 3 * X) * S) * S⁻¹) / 2

theorem main : ∀ S : PowerSeries ℚ, constantCoeff S = 1 → S ^ 2 = 1 - 6 * X + 5 * X ^ 2 →
    ∀ n : ℕ, 4 ≤ n →
      -2 * ((n : ℚ) + 2) * (239 * n - 1252) * a S n
        + 21 * (220 * (n : ℚ) ^ 2 - 997 * n - 578) * a S (n - 1)
        + (-12902 * (n : ℚ) ^ 2 + 76676 * n - 77157) * a S (n - 2)
        + 15 * ((n : ℚ) - 3) * (584 * n - 2237) * a S (n - 3) = 0 := by
  sorry

end OMA.S_oeis_a126180
