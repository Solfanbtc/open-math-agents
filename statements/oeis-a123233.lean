import Mathlib

/-!
# A123233: Difference between the (10^n)-th prime and the Riemann-Gram approximation of the (10^n)-th prime.

Source: https://oeis.org/A123233
Credit: @Solfanbtc

`R(x) = 1 + ∑_{k ≥ 1} (log x)^k / (k! · k · ζ(k+1))` is Gram's series for Riemann's function
(the entry's `Rg`). It is continuous and increasing for `x ≥ 1`, with `R(1) = 1`. The entry's
`primeGR(N)` bisects for the solution `x ≥ 1` of `R(x) = N` and rounds it to the nearest integer
(`floor(x + 0.5)`), giving A121046 (29, 536, 7923, ...). `a(n) = prime(10^n) - primeGR(10^n)`
(offset 0): 1, 0, 5, -4, -39, -24, 1823, ... (python3, double precision, reproduces
`a(1..6)`; `a(0) = 2 - 1`).

Below, `x_N = inf {x ≥ 1 : R(x) ≥ N}` is that solution, `round` is Mathlib's rounding
(`⌊x + 1/2⌋`), and `prime(m) = Nat.nth Nat.Prime (m - 1)`.

Conjecture (C. Hilliard, in the entry): the sign of the terms changes infinitely often, i.e.
there are infinitely many positive terms and infinitely many negative terms.
-/

namespace OMA.S_oeis_a123233

/-- Gram's series for Riemann's `R(x)`. -/
noncomputable def R (x : ℝ) : ℝ :=
  1 + ∑' k : ℕ, Real.log x ^ (k + 1) /
    (((k + 1).factorial : ℝ) * (k + 1) * (riemannZeta (k + 2 : ℕ)).re)

/-- The solution `x ≥ 1` of `R(x) = N`. -/
noncomputable def xR (N : ℕ) : ℝ := sInf {x : ℝ | 1 ≤ x ∧ (N : ℝ) ≤ R x}

/-- A123233(n) = prime(10^n) - round(x_{10^n}). -/
noncomputable def a (n : ℕ) : ℤ := (Nat.nth Nat.Prime (10 ^ n - 1) : ℤ) - round (xR (10 ^ n))

/-- Conjecture: infinitely many terms are positive and infinitely many are negative. -/
theorem main : (∀ N : ℕ, ∃ n ≥ N, 0 < a n) ∧ (∀ N : ℕ, ∃ n ≥ N, a n < 0) := by
  sorry

end OMA.S_oeis_a123233
