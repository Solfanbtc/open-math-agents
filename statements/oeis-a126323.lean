import Mathlib

/-!
# A126323: Number of branches of length 1 in all hex trees with n edges.

Source: https://oeis.org/A126323
Credit: @Solfanbtc

The entry gives the g.f. `G(z) = (1-3z)^2 [2 - 9z + 5z^2 - (2-3z) S] / (2 z^2 S)` with
`S = sqrt(1 - 6z + 5z^2)` (offset 0), and `a(n)` is the coefficient of `z^n`. Here `S` is the
power series square root with constant term 1, and `G` is determined by
`2 z^2 S G = (1-3z)^2 (2 - 9z + 5z^2 - (2-3z) S)` (`ℚ⟦X⟧` is a domain and `S` is a unit).

Conjecture (R. J. Mathar, Jun 17 2016):
`-(n+2)(1176n^2+350135n-2095015) a(n) + 3(-392n^3+1110577n^2-6230546n-1231580) a(n-1)
  + (43512n^3-9103273n^2+68264245n-103131090) a(n-2) - 15(n-4)(2744n^2-398547n+1917624) a(n-3)
  = 0`.

Range (minimal fix): the recurrence fails at `n = 3`, the first `n` with all indices
nonnegative. A python check shows it for every `4 ≤ n ≤ 22` (all terms of %S, %T, %U), so it is
stated for `n ≥ 4`. The power series conditions reproduce all listed terms.
-/

namespace OMA.S_oeis_a126323

open PowerSeries

/-- Mathar's recurrence for the coefficients of the g.f. of A126323, for `n ≥ 4`. -/
theorem main : ∀ S G : ℚ⟦X⟧, S ^ 2 = 1 - 6 * X + 5 * X ^ 2 → coeff 0 S = 1 →
    2 * X ^ 2 * S * G = (1 - 3 * X) ^ 2 * (2 - 9 * X + 5 * X ^ 2 - (2 - 3 * X) * S) →
    ∀ n : ℕ, 4 ≤ n →
      let m : ℚ := n; -(m + 2) * (1176 * m ^ 2 + 350135 * m - 2095015) * coeff n G
        + 3 * (-392 * m ^ 3 + 1110577 * m ^ 2 - 6230546 * m - 1231580) * coeff (n - 1) G
        + (43512 * m ^ 3 - 9103273 * m ^ 2 + 68264245 * m - 103131090) * coeff (n - 2) G
        - 15 * (m - 4) * (2744 * m ^ 2 - 398547 * m + 1917624) * coeff (n - 3) G = 0 := by
  sorry

end OMA.S_oeis_a126323
