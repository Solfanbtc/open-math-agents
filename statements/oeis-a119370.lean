import Mathlib

/-!
# A119370: G.f. satisfies A(x) = 1 + x*A(x)^2 + x^2*(A(x)^2 - A(x)).

Source: https://oeis.org/A119370
Credit: @Solfanbtc

The g.f. `A(x) = 1 + x + 2x^2 + 6x^3 + 19x^4 + ...` is the power series with
`A = 1 + x A^2 + x^2 (A^2 - A)`. This equation has exactly one solution in `ℚ⟦X⟧`: comparing
coefficients, the constant term is 1 and each coefficient is determined by the earlier ones
(the other root of the quadratic is not a power series). So `main` quantifies over every
power series `A` satisfying it.

Conjecture (P. Bala, Sep 10 2024, in the entry):
`A(x) = 1 + x exp(∑_{n ≥ 1} g(n, x) x^n / n)` with `g(n, x) = ∑_{k=0}^{n} binomial(n, k)^2 (1+x)^k`.
The series `S(x) = ∑_{n ≥ 1} g(n, x) x^n / n` has zero constant term, and its coefficient of `x^m`
is `∑_{n=1}^{m} (1/n) ∑_{k=0}^{n} binomial(n, k)^2 binomial(k, m - n)` (from
`(1+x)^k = ∑_j binomial(k, j) x^j` with `j = m - n`); `exp(S)` is the substitution of `S` into
the exponential series (`PowerSeries.subst`). python3 (exact rationals): `1 + x exp(S)`
reproduces the 26 listed terms.
-/

namespace OMA.S_oeis_a119370

open PowerSeries

/-- `S(x) = ∑_{n ≥ 1} g(n, x) x^n / n`, coefficient by coefficient. -/
noncomputable def S : PowerSeries ℚ :=
  PowerSeries.mk fun m =>
    ∑ n ∈ Finset.Icc 1 m, (1 / (n : ℚ)) *
      ∑ k ∈ Finset.range (n + 1), ((Nat.choose n k) ^ 2 * Nat.choose k (m - n) : ℚ)

/-- Bala's conjecture: the g.f. of A119370 equals `1 + x exp(S(x))`. -/
theorem main : ∀ A : PowerSeries ℚ, A = 1 + X * A ^ 2 + X ^ 2 * (A ^ 2 - A) →
    A = 1 + X * PowerSeries.subst S (PowerSeries.exp ℚ) := by
  sorry

end OMA.S_oeis_a119370
