import Mathlib

/-!
# A134972: Decimal expansion of 2 divided by golden ratio = 2/phi = 4/(1 + sqrt(5)) = 2*(-1 + phi).

Source: https://oeis.org/A134972
Credit: @Solfanbtc

The constant is `2/φ = √5 - 1 = 1.2360679...`. A225701 is the expansion of `χ(q)^5 / χ(q^5)`,
where `χ(q) = Π_{n ≥ 1} (1 + q^(2n-1))` is Ramanujan's chi function (A000700):
1, 5, 10, 15, 30, 55, 80, ...

Conjecture (S. Plouffe, Sep 09 2025, OEIS %F): `2/φ = Σ_{k ≥ 0} A225701(k) / exp(kπ)`. The terms
grow like `exp(2π√(k/5))`, so the series converges. Numerically (Python, 80 terms) the sum is
1.2360679774997898, equal to `√5 - 1` to double precision.

In Lean, `[q^k]` of the infinite products only involves the factors `1 + q^m` with `m ≤ k`. So
`A225701(k) = [q^k] (Π_{n<k+1} (1 + q^(2n+1)))^5 · (Π_{n<k+1} (1 + q^(5(2n+1))))⁻¹`, computed in
`ℚ⟦q⟧` (the second product has constant term 1). This reproduces the data.
-/

namespace OMA.S_oeis_a134972

open PowerSeries

/-- A225701(k), the coefficient of `q^k` in `χ(q)^5 / χ(q^5)`. -/
noncomputable def A225701 (k : ℕ) : ℚ :=
  coeff k ((∏ n ∈ Finset.range (k + 1), (1 + X ^ (2 * n + 1) : PowerSeries ℚ)) ^ 5 *
    (∏ n ∈ Finset.range (k + 1), (1 + X ^ (5 * (2 * n + 1)) : PowerSeries ℚ))⁻¹)

theorem main :
    2 / goldenRatio = ∑' k : ℕ, (A225701 k : ℝ) / Real.exp (k * Real.pi) := by
  sorry

end OMA.S_oeis_a134972
