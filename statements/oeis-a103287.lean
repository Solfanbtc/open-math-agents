import Mathlib

/-!
# A103287: Main diagonal of triangle A103286, in which row n+1 is formed by sorting, in ascending order, the result of the convolution of row n with {2,1}.

Source: https://oeis.org/A103287
Credit: @Solfanbtc

Triangle A103286: row 0 is `[1]`; row `n+1` is the convolution of row `n` with `{2, 1}`
(`B_0 = 2A_0`, `B_i = 2A_i + A_{i-1}`, `B_n = A_{n-1}`, as in the PARI program), sorted in
ascending order. `a(n)` (offset 0) is the main-diagonal entry `T(n, n)`, the last (largest)
entry of row `n`: 1, 2, 5, 12, 30, 77, 202, ... The definitions below were evaluated in Lean
and give `a(0..13)` and rows 4 and 9 as in the data.

Conjecture (P. D. Hanna, OEIS %F): `a(n) ~ 3^n log_3(n) / (18 n)`, i.e. the ratio tends to 1.
Numerically (Python) the ratio `a(n) / (3^n log_3(n) / (18 n))` is about 16.1 at `n = 10`,
13.3 at `n = 26`, 10.5 at `n = 100`, and 8.3 at `n = 500`, decreasing slowly. This does not
settle the conjecture either way.
-/

namespace OMA.S_oeis_a103287

/-- Convolution of a row with `{2, 1}`. -/
def conv (l : List ℕ) : List ℕ := List.zipWith (· + ·) (l.map (2 * ·) ++ [0]) (0 :: l)

/-- Row `n` of A103286. -/
def row : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => (conv (row n)).mergeSort (· ≤ ·)

/-- A103287(n) = T(n, n), the last entry of row `n`. -/
def a (n : ℕ) : ℕ := (row n).getLastD 0


theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / ((3 : ℝ) ^ n * Real.logb 3 n / (18 * n)))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a103287
