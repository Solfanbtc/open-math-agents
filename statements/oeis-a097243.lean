import Mathlib

/-!
# A097243: Expansion of 1 + 32 * (eta(q^4) / eta(q))^8 in powers of q.

Source: https://oeis.org/A097243
Credit: @Solfanbtc

With Dedekind's `η(q) = q^{1/24} ∏_{k ≥ 1} (1 - q^k)`, `(η(q^4)/η(q))^8 = q ∏_{k ≥ 1}
((1 - q^{4k})/(1 - q^k))^8 = q ∏_{k ≥ 1} (1 + q^k + q^{2k} + q^{3k})^8` (as in the entry's
PARI/Mathematica programs, `1 + 32 x (η(x^4)/η(x))^8`). Hence `a(0) = 1` and, for `n ≥ 1`,
`a(n) = 32 · [q^{n-1}] ∏_{k ≥ 1} (1 + q^k + q^{2k} + q^{3k})^8`. The coefficient of `q^m` in
the infinite product equals that of the finite product over `1 ≤ k ≤ m` (the other factors are
`≡ 1 mod q^{m+1}`), which is how `a` is defined below.

Conjecture (Simon Plouffe, Sep 09 2025): `∑_{k ≥ 0} a(k) / exp(k π) = 3`.
Stated with `HasSum` (the series converges, as `a(n) ~ exp(2π√n)/(16 n^{3/4})`).
Checked with python3: the definition reproduces all 26 data terms (%S, %T, %U), and the partial
sum over `k ≤ 150` equals `3` to 50 decimal digits.
-/

namespace OMA.S_oeis_a097243

open Polynomial Real

/-- `∏_{k=1}^{m} (1 + X^k + X^{2k} + X^{3k})^8`. -/
noncomputable def prodPoly (m : ℕ) : ℤ[X] :=
  ∏ k ∈ Finset.Icc 1 m, (1 + X ^ k + X ^ (2 * k) + X ^ (3 * k)) ^ 8

/-- A097243: coefficients of `1 + 32 (η(q^4)/η(q))^8`. -/
noncomputable def a (n : ℕ) : ℤ :=
  if n = 0 then 1 else 32 * (prodPoly (n - 1)).coeff (n - 1)

/-- Plouffe's conjecture: `∑_{k ≥ 0} a(k) e^{-kπ} = 3`. -/
theorem main : HasSum (fun k : ℕ => (a k : ℝ) / exp (k * π)) 3 := by
  sorry

end OMA.S_oeis_a097243
