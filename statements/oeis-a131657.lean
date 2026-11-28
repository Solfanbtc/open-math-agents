import Mathlib

/-!
# A131657: For n >= 1, put A_n(z) = Sum_{j>=0} (n*j)!/(j!^n) * z^j and B_n(z) = Sum_{j>=0} (n*j)!/(j!^n) * z^j * (Sum_{k=1..j*n} (1/k)), and let b(n) be the largest integer for which exp(B_n(z)/(b(n)*A_n(z))) has integral coefficients.

Source: https://oeis.org/A131657
Credit: @Solfanbtc

`A_n(z) = ∑_j (nj)!/(j!)^n z^j` and `B_n(z) = ∑_j (nj)!/(j!)^n H_{nj} z^j` (`H_m` the harmonic
numbers) in `ℚ⟦z⟧`; `A_n` has constant term 1, so `B_n / A_n` is a power series, with constant
term 0, and `exp(B_n/(b A_n))` is the substitution into the exponential series. `b(n)` is the
largest positive integer `b` for which all coefficients of `exp(B_n/(b A_n))` are integers
(offset 1): 1, 1, 1, 2, 2, 36, 36, 144, ...

Conjecture (C. Krattenthaler and T. Rivoal, as recorded by P. Hadjicostas in the entry):
`b(n) = n! Ξ(n)`, where `Ξ(1) = 1`, `Ξ(7) = 1/140`, and for `n ≠ 1, 7`,
`Ξ(n) = ∏_{p ≤ n prime} p^min(2, v_p(H_n))` (`v_p` the `p`-adic valuation of the rational `H_n`;
it may be negative). python3: `n! Ξ(n)` equals all 24 listed terms.

python3 on the definition (exact rationals): for `n ≤ 6` the largest `b ≤ 4 a(n) + 2` giving
integral coefficients up to `z^24` is the listed `a(n)`. For `n = 7`, the general formula would
give `7! · 3/140 = 108` (`H_7 = 363/140`), and `exp(B_7/(108 A_7))` is still integral up to
`z^279`, so the exception `Ξ(7) = 1/140` (i.e. `b(7) = 36`, as listed) is not visible at that
order.
-/

namespace OMA.S_oeis_a131657

open PowerSeries

/-- `A_n(z)`. -/
noncomputable def A (n : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun j => ((n * j).factorial : ℚ) / (j.factorial : ℚ) ^ n

/-- `B_n(z)`. -/
noncomputable def B (n : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun j => ((n * j).factorial : ℚ) / (j.factorial : ℚ) ^ n *
    ∑ k ∈ Finset.Icc 1 (j * n), (1 / (k : ℚ))

/-- All coefficients of `exp(B_n / (b A_n))` are integers. -/
def IntegralFor (n b : ℕ) : Prop :=
  ∀ m : ℕ, ∃ z : ℤ,
    coeff m (PowerSeries.subst ((1 / (b : ℚ)) • (B n * (A n)⁻¹)) (PowerSeries.exp ℚ)) = z

/-- `b(n)` = A131657(n): the largest such positive integer `b`. -/
noncomputable def bn (n : ℕ) : ℕ := sSup {b : ℕ | 0 < b ∧ IntegralFor n b}

/-- `Ξ(n)`. -/
noncomputable def Ξ (n : ℕ) : ℚ :=
  if n = 1 then 1 else if n = 7 then 1 / 140 else
    ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
      (p : ℚ) ^ min (2 : ℤ) (padicValRat p (∑ k ∈ Finset.Icc 1 n, (1 / (k : ℚ))))

/-- The Krattenthaler-Rivoal conjecture: `b(n) = n! Ξ(n)`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → (bn n : ℚ) = (n.factorial : ℚ) * Ξ n := by
  sorry

end OMA.S_oeis_a131657
