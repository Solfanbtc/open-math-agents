import Mathlib

/-!
# A174491: Denominator in the coefficient of x^n in exp( Sum_{m>=1} x^m/(m*2^(m^2)) ).

Source: https://oeis.org/A174491
Credit: @Solfanbtc

`a(n)` (offset 0) is the denominator of the coefficient of `x^n` in
`exp(Σ_{m ≥ 1} x^m / (m · 2^(m^2)))`: 1, 2, 32, 512, 262144, 33554432, ...

Conjecture (OEIS A174491): `a(n) = 2^(n^2) · A006519(n)`, where A006519(n) is the highest power of
2 dividing `n` (so for `n ≥ 1`, the offset of A006519). We state it for `n ≥ 1`, writing
A006519(n) as `2^(v_2(n))`. The exponential of a series with zero constant term is
`PowerSeries.subst S (PowerSeries.exp ℚ)`. Python3 (exact rationals) confirms the claim for
`1 ≤ n < 40`.
-/

namespace OMA.S_oeis_a174491

open PowerSeries

/-- `Σ_{m ≥ 1} x^m / (m 2^(m^2))`. -/
def S : ℚ⟦X⟧ := mk fun m => if m = 0 then 0 else 1 / ((m : ℚ) * 2 ^ (m ^ 2))

/-- The conjectured formula for the denominators. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    (coeff n (PowerSeries.subst S (exp ℚ))).den = 2 ^ (n ^ 2) * 2 ^ (padicValNat 2 n) := by
  sorry

end OMA.S_oeis_a174491
