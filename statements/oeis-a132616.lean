import Mathlib

/-!
# A132616: Column 0 of triangle A132615.

Source: https://oeis.org/A132616
Credit: @Solfanbtc

The triangle `T` = A132615 (rows and columns from 0) is lower triangular with `T(0, 0) = 1`, and
row `n + 1` of `T` is row `n` of `T^(2n-1)` followed by a 1. For `n = 0` the power is `T^(-1)`,
whose `(0, 0)` entry is 1, so row 1 is `1, 1`; for `n ≥ 1` the power is a natural one, and row
`n` of `T^(2n-1)` only involves rows `0..n` of `T`. This is the construction below (as in the
entry's Maple program): `rows m` lists rows `0..m`. A132616(n) = `T(n, 0)`: 1, 1, 1, 6, 80,
1666, ... (`#eval` reproduces rows 0..6 of the triangle and `a(0..8)`).

Conjecture (B. W. J. Irwin, 2016, in the entry): `a(n)` is given by nested sums,
`a(2) = ∑_{i=1}^{1} 1`, `a(3) = ∑_{i=1}^{1+2} ∑_{j=1}^{i} 1`,
`a(4) = ∑_{i=1}^{1+4} ∑_{j=1}^{i+2} ∑_{k=1}^{j} 1`, ..., with the even numbers 2, 4, 6, ...
In general (M. Somos's program in the entry) `a(n) = S(n, 1)` with `S(n, k) = 1` for `n < 2` and
`S(n, k) = ∑_{i=1}^{k + 2(n-2)} S(n-1, i)`. `main` states `T(n, 0) = S(n, 1)` for `n ≥ 2`
(`#eval` agrees for `n ≤ 8`).
-/

namespace OMA.S_oeis_a132616

/-- The `m × m` matrix whose rows are the given lists (padded with zeros). -/
def toMat (rs : List (List ℤ)) (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => (rs.getD i []).getD j 0

/-- Rows `0..m` of the triangle A132615. -/
def rows : ℕ → List (List ℤ)
  | 0 => [[1]]
  | 1 => [[1], [1, 1]]
  | m + 2 =>
    let rs := rows (m + 1)
    let P := toMat rs (m + 2) ^ (2 * (m + 2) - 3)
    rs ++ [(List.ofFn fun k : Fin (m + 2) => P (Fin.last (m + 1)) k) ++ [1]]

/-- `T(n, k)`, the triangle A132615. -/
def T (n k : ℕ) : ℤ := ((rows n).getD n []).getD k 0

/-- Irwin's nested sums, in Somos's recursive form. -/
def S : ℕ → ℕ → ℕ
  | 0, _ => 1
  | 1, _ => 1
  | n + 2, k => ∑ i ∈ Finset.Icc 1 (k + 2 * n), S (n + 1) i

/-- Irwin's conjecture: column 0 of A132615 is given by the nested sums. -/
theorem main : ∀ n : ℕ, 2 ≤ n → T n 0 = (S n 1 : ℤ) := by
  sorry

end OMA.S_oeis_a132616
