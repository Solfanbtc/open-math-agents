import Mathlib

/-!
# A121320: Number of vertices in all ordered (plane) trees with n edges that are at distance two from all the leaves above them.

Source: https://oeis.org/A121320
Credit: @Solfanbtc

The entry gives the g.f. `G(x) = x^2 (1 + 1/sqrt(1-4x)) / (2 - 2x - 2x^2)` (offset 0), and
`a(n)` is the coefficient of `x^n`. Here `S` is the power series square root of `1 - 4x` with
constant term 1, `T = 1/S` (so `S * T = 1`), and `(2 - 2x - 2x^2) G = x^2 (1 + T)`.

Conjecture (R. J. Mathar, Jun 22 2016):
`(-n+2) a(n) + (5n-12) a(n-1) + (-3n+8) a(n-2) + 2(-2n+5) a(n-3) = 0`.

Range (minimal fix): at `n = 3`, the first `n` where all indices are nonnegative, the left side
is `-1*2 + 3*1 + 0 + 0 = 1 ≠ 0`. A python check shows the recurrence for every `4 ≤ n ≤ 26`
(all terms of %S, %T, %U), so it is stated for `n ≥ 4`. The power series conditions reproduce
all listed terms.
-/

namespace OMA.S_oeis_a121320

open PowerSeries

/-- Mathar's recurrence for the coefficients of the g.f. of A121320, for `n ≥ 4`. -/
theorem main : ∀ S T G : ℚ⟦X⟧, S ^ 2 = 1 - 4 * X → coeff 0 S = 1 → S * T = 1 →
    (2 - 2 * X - 2 * X ^ 2) * G = X ^ 2 * (1 + T) →
    ∀ n : ℕ, 4 ≤ n →
      (-(n : ℚ) + 2) * coeff n G + (5 * (n : ℚ) - 12) * coeff (n - 1) G
        + (-3 * (n : ℚ) + 8) * coeff (n - 2) G
        + 2 * (-2 * (n : ℚ) + 5) * coeff (n - 3) G = 0 := by
  sorry

end OMA.S_oeis_a121320
