import Mathlib

/-!
# A163921: G.f.: A(x) = exp( Sum_{n>=1} A( sigma(n)*x )^n*x^n/n ).

Source: https://oeis.org/A163921
Credit: @Solfanbtc

A163921 is the integer sequence whose g.f. satisfies `A(x) = exp(Σ_{n ≥ 1} A(σ(n) x)^n x^n / n)`.

Conjecture (P. D. Hanna, OEIS A163921): if `F(x) = exp(Σ_{n ≥ 1} L(n) x^n / n)` is an integer
series, then the g.f. `G` satisfying `G(x) = exp(Σ_{n ≥ 1} G(L(n) x)^n x^n / n)` is also an integer
series (A163921 is the case `L = σ`, A157675 the case `L(n) = 2^n`).

Formalization over `ℚ⟦X⟧`, for an integer sequence `L` (`L(0)` is not used):
* `exp(S)` for a series `S` with zero constant term is `PowerSeries.subst S (PowerSeries.exp ℚ)`;
* `G(c x)` is `PowerSeries.rescale c G`;
* the inner sum is given coefficientwise: the coefficient of `x^m` is
  `Σ_{n=1}^{m} [x^m] (G(L(n) x)^n x^n) / n` (terms with `n > m` vanish because of `x^n`).
The equation determines `G` uniquely (the coefficient of `x^m` on the right only involves
coefficients of `G` below `m`), so we state the claim for every solution `G`.
"Integer series" means every coefficient is an integer.
Python3: for `L = σ` the solution reproduces the listed terms 1, 1, 2, 7, 41, 385, 5769, ...
-/

namespace OMA.S_oeis_a163921

open PowerSeries

/-- Every coefficient is an integer. -/
def IntSeries (f : ℚ⟦X⟧) : Prop := ∀ n : ℕ, ∃ z : ℤ, coeff n f = z

/-- `Σ_{n ≥ 1} L(n) x^n / n`. -/
def logSeries (L : ℕ → ℤ) : ℚ⟦X⟧ := mk fun n => if n = 0 then 0 else (L n : ℚ) / n

/-- `Σ_{n ≥ 1} G(L(n) x)^n x^n / n`, coefficientwise. -/
noncomputable def innerSum (L : ℕ → ℤ) (G : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  mk fun m => ∑ n ∈ Finset.Icc 1 m, coeff m ((rescale (L n : ℚ) G) ^ n * X ^ n) / n

/-- Hanna's conjecture. -/
theorem main : ∀ L : ℕ → ℤ, IntSeries (PowerSeries.subst (logSeries L) (exp ℚ)) →
    ∀ G : ℚ⟦X⟧, G = PowerSeries.subst (innerSum L G) (exp ℚ) → IntSeries G := by
  sorry

end OMA.S_oeis_a163921
