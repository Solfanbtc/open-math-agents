import Mathlib

/-!
# A107055: Integer part of Sum{k>=0} Sum{j=0..k} n^j*A107045(k,j)/A107046(k,j).

Source: https://oeis.org/A107055
Credit: @Solfanbtc

`T(k, j) = A107045(k, j) / A107046(k, j)` is the matrix inverse of the lower triangular matrix
`A079901(r, c) = r^c` (`0 ≤ c ≤ r`, with `0^0 = 1`). Since the matrix is lower triangular, row
`k` of the inverse is row `k` of the inverse of its `(k+1) × (k+1)` leading block, which is how
`T` is defined below. With `R_k(y) = Σ_{j=0}^{k} T(k, j) y^j`, `a(n) = ⌊Σ_{k ≥ 0} R_k(n)⌋`
(`n ≥ 1`; the series converges, its terms decaying very fast).
Checked with python (exact rationals, 70 terms of the series): `T(4, ·) = -11/6912, 1/576, 1/192,
-1/108, 1/256` as in A107045/A107046, and the definition reproduces every term of %S, %T, %U
(`a(1..38)`).

Conjecture (in the entry): `lim a(n+1)/a(n)` exists and equals `exp(exp(-1))`. (The listed
ratios decrease slowly: `1.4718, …, 1.4669` for `n = 31..37`, against `e^(1/e) = 1.44467`.)
-/

namespace OMA.S_oeis_a107055

open Filter Topology

/-- The lower triangular matrix `(r^c)_{0 ≤ c ≤ r ≤ k}` (A079901). -/
def M (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ :=
  Matrix.of fun r c => if c ≤ r then ((r : ℕ) : ℚ) ^ (c : ℕ) else 0

/-- `T(k, j) = A107045(k, j) / A107046(k, j)`: row `k` of the inverse of `(r^c)`. -/
noncomputable def T (k : ℕ) (j : Fin (k + 1)) : ℚ := (M k)⁻¹ (Fin.last k) j

/-- `R_k(y) = Σ_{j ≤ k} T(k, j) y^j`. -/
noncomputable def R (k : ℕ) (y : ℚ) : ℚ := ∑ j : Fin (k + 1), T k j * y ^ (j : ℕ)

/-- `a(n) = ⌊Σ_{k ≥ 0} R_k(n)⌋`. -/
noncomputable def a (n : ℕ) : ℤ := ⌊∑' k : ℕ, ((R k n : ℚ) : ℝ)⌋

/-- `a(n+1)/a(n) → exp(exp(-1))`. -/
theorem main : Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / a n) atTop
    (𝓝 (Real.exp (Real.exp (-1)))) := by
  sorry

end OMA.S_oeis_a107055
