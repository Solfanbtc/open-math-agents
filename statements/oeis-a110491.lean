import Mathlib

/-!
# A110491: Expansion of e.g.f.: sqrt(1+2x)/sqrt(1-2x).

Source: https://oeis.org/A110491
Credit: @Solfanbtc

`a(n) = n! [x^n] sqrt((1+2x)/(1-2x))` (offset 0). Here `S` is the power series with constant
term 1 and `(1-2x) S^2 = 1+2x`, which determines `S` uniquely, and `a(n) = n! * coeff n S`.

Conjecture (Lechoslaw Ratajczak, Aug 04 2021): `{a(n-1), n ≥ 1}` is the T-transform of
A093178, where T maps `{b(n), n ≥ 1}` to `c(n) = det(M_n)`, with `M_n` the `n × n` matrix with
`M_n(i,j) = b(2j)` for `i > j` and `M_n(i,j) = b(i+j-1)` for `i ≤ j` (`1 ≤ i, j ≤ n`).
A093178(n) is 1 for even `n` and `n` for odd `n`, i.e. `n^(n mod 2)`.

In Lean the indices are 0-based (`i, j : Fin n` stand for `i+1, j+1`), so the entries are
`b(2(j+1))` for `j < i` and `b(i+j+1)` otherwise. A python check with exact rationals confirms
`det(M_n) = a(n-1)` for `n = 1..19`, i.e. for all terms of %S, %T, %U.
-/

namespace OMA.S_oeis_a110491

open PowerSeries

/-- A093178: `b(n) = n^(n mod 2)` (1 for even `n`, `n` for odd `n`). -/
def b (n : ℕ) : ℚ := (n : ℚ) ^ (n % 2)

/-- The matrix `M_n` of the T-transform of `b`, with 0-based indices. -/
def M (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if (j : ℕ) < i then b (2 * ((j : ℕ) + 1)) else b ((i : ℕ) + j + 1)

/-- Ratajczak's conjecture: `det(M_n) = a(n-1)` for all `n ≥ 1`. -/
theorem main : ∀ S : ℚ⟦X⟧, coeff 0 S = 1 → (1 - 2 * X) * S ^ 2 = 1 + 2 * X →
    ∀ n : ℕ, 1 ≤ n → (M n).det = ((n - 1).factorial : ℚ) * coeff (n - 1) S := by
  sorry

end OMA.S_oeis_a110491
