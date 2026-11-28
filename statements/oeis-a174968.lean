import Mathlib

/-!
# A174968: Decimal expansion of (1 + sqrt(2))/2.

Source: https://oeis.org/A174968
Credit: @Solfanbtc

A131126 (offset 0) is the expansion of `(φ(q^2) / φ(-q))^2` in powers of `q`, where
`φ(q) = Σ_{m ∈ ℤ} q^(m^2) = 1 + 2 Σ_{m ≥ 1} q^(m^2)` is Ramanujan's theta function (A000122).
Data: 1, 4, 16, 48, 128, 312, 704, 1504, 3072, 6036, ...

Conjecture (S. Plouffe, Sep 09 2025, OEIS A174968 and A131126):
`Σ_{k ≥ 0} A131126(k) / exp(k π) = (1 + √2)/2`.
We state it with `HasSum`, which also asserts that the series converges (it does, since
`A131126(n) ~ exp(π √(2n)) / (16 · 2^(1/4) · n^(3/4))`).

Checked with python3: this power-series definition reproduces the 33 listed terms of A131126,
and the partial sum over `k < 200` agrees with `(1 + √2)/2` to double precision.
-/

namespace OMA.S_oeis_a174968

/-- `φ(q) = Σ_{m ∈ ℤ} q^(m^2)`: coefficient 1 at 0, 2 at positive squares, 0 elsewhere. -/
noncomputable def phi : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 1 else if IsSquare n then 2 else 0

/-- `φ(q^2)`. -/
noncomputable def phiSq : PowerSeries ℚ :=
  PowerSeries.mk fun n => if Even n then PowerSeries.coeff (n / 2) phi else 0

/-- `φ(-q)`. -/
noncomputable def phiNeg : PowerSeries ℚ :=
  PowerSeries.mk fun n => (-1) ^ n * PowerSeries.coeff n phi

/-- A131126(n): the coefficient of `q^n` in `(φ(q^2) / φ(-q))^2`. -/
noncomputable def A131126 (n : ℕ) : ℚ :=
  PowerSeries.coeff n ((phiSq * phiNeg⁻¹) ^ 2)

/-- Plouffe's conjecture: `Σ_{k ≥ 0} A131126(k) / e^(kπ) = (1 + √2)/2`. -/
theorem main :
    HasSum (fun k : ℕ => (A131126 k : ℝ) / Real.exp (k * Real.pi)) ((1 + Real.sqrt 2) / 2) := by
  sorry

end OMA.S_oeis_a174968
