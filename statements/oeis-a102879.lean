import Mathlib

/-!
# A102879: A Chebyshev transform of the first kind of the central binomial numbers.

Source: https://oeis.org/A102879
Credit: @Solfanbtc

A102879 is the image of `1/sqrt(1-4x)` under `g(x) ↦ ((1-x^2)/(1+x^2)) g(x/(1+x^2))`, with
g.f. `G = (1-x^2)/sqrt(1-4x+2x^2-4x^3+x^4)`. Here `S` is the power series square root of
`1-4x+2x^2-4x^3+x^4` with constant term 1, and `G` is determined by `S * G = 1 - x^2`.

Conjecture (R. J. Mathar, Nov 09 2012): for `n ≥ 4` (the least `n` for which every index is
nonnegative),
`n(n-3) a(n) - 2(2n-1)(n-3) a(n-1) + 2(2-4n+n^2) a(n-2) - 2(n-1)(2n-7) a(n-3)
  + (n-1)(n-4) a(n-4) = 0`.
The entry reports that the conjecture was verified by Robert Israel (Aug 28 2018), using the
differential equation `x(x^2+1)(x^2-4x+1) g'' + (4x^4-10x^3+2x^2+2x-2) g' + 4(x^2-x+1) g = 0`
satisfied by the g.f. A python check confirms the recurrence on all terms of %S, %T, %U, and
that these power series conditions give those terms.
-/

namespace OMA.S_oeis_a102879

open PowerSeries

/-- Mathar's recurrence for the coefficients of the g.f. of A102879, for `n ≥ 4`. -/
theorem main : ∀ S G : ℚ⟦X⟧, S ^ 2 = 1 - 4 * X + 2 * X ^ 2 - 4 * X ^ 3 + X ^ 4 →
    coeff 0 S = 1 →
    S * G = 1 - X ^ 2 →
    ∀ n : ℕ, 4 ≤ n →
      (n : ℚ) * ((n : ℚ) - 3) * coeff n G
        - 2 * (2 * (n : ℚ) - 1) * ((n : ℚ) - 3) * coeff (n - 1) G
        + 2 * (2 - 4 * (n : ℚ) + (n : ℚ) ^ 2) * coeff (n - 2) G
        - 2 * ((n : ℚ) - 1) * (2 * (n : ℚ) - 7) * coeff (n - 3) G
        + ((n : ℚ) - 1) * ((n : ℚ) - 4) * coeff (n - 4) G = 0 := by
  sorry

end OMA.S_oeis_a102879
