import Mathlib

/-!
# A143991: Numerators of numbers with g.f. exp(1-(1-x)^(1/2)).

Source: https://oeis.org/A143991
Credit: @Solfanbtc

`c(n) = [x^n] exp(1 - √(1-x))` (offset 0): 1, 1/2, 1/4, 7/48, 37/384, ..., and `a(n)` is the numerator
of `c(n)`. In Lean, `y = 1 - √(1-x) = -Σ_{k ≥ 1} C(1/2, k) (-x)^k` has zero constant term, so
`[x^n] exp(y) = [x^n] Σ_{m=0}^{n} y^m / m!`.

Conjecture (Stefano Spezia, Mar 12 2025, OEIS %F): for `n > 0`,
`a(n) = numerator((e/π) ∫_{-∞}^{∞} cos(x)/(1 + x²)^n dx)`. The quantity `(e/π) ∫ ...` is rational:
`1, 1, 7/8, 37/48, 133/192, ...` for `n = 1, 2, 3, ...`. The statement asserts it equals a rational
`q` whose numerator is that of `c(n)`. Checked in Python for `1 ≤ n < 16`, using the classical
closed form of the integral.
-/

namespace OMA.S_oeis_a143991

open PowerSeries

/-- `y = 1 - √(1-x)`. -/
noncomputable def y : PowerSeries ℚ :=
  PowerSeries.mk fun k => if k = 0 then 0 else -(Ring.choose (1 / 2 : ℚ) k * (-1) ^ k)

/-- `c(n) = [x^n] exp(1 - √(1-x))`. -/
noncomputable def c (n : ℕ) : ℚ :=
  coeff n (∑ m ∈ Finset.range (n + 1), (1 / (m.factorial : ℚ)) • y ^ m)

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ q : ℚ,
    Real.exp 1 / Real.pi * ∫ x : ℝ, Real.cos x / (1 + x ^ 2) ^ n = q ∧ q.num = (c n).num := by
  sorry

end OMA.S_oeis_a143991
