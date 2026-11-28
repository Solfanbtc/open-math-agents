import Mathlib

/-!
# A114534: a(n) is the permanent of the n X n matrix M defined as follows: if we concatenate the rows of M to form a vector v of length n^2, v_i is the i-th Fibonacci number.

Source: https://oeis.org/A114534
Credit: @Solfanbtc

`M` is the `n × n` matrix whose rows, concatenated, are `F(0), F(1), ..., F(n^2 - 1)`; with
0-based indices, `M i j = F(i n + j)`. E.g. `n = 3`: `[0, 1, 1; 2, 3, 5; 8, 13, 21]`.
A114534 (offset 2) is the permanent of `M`.

Conjecture (S. Severini, in the entry): the rank of `M` is 2 for every `n`. The entry's offset is
2 (for `n = 1`, `M = [0]` has rank 0), and J. S. Macías (2026, in the entry) notes that it is true
for `n ≥ 2`, see the Weston paper cited there: every row `(F(m + j))_j` is a combination of the
rows `(F(j))_j` and `(F(j+1))_j`. `main` states it over `ℚ` for `n ≥ 2`.
-/

namespace OMA.S_oeis_a114534

/-- The matrix `M`, `M i j = F(i n + j)`. -/
def M (n : ℕ) : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => (Nat.fib (i * n + j) : ℚ)

/-- The rank of `M` is 2 for every `n ≥ 2`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → (M n).rank = 2 := by
  sorry

end OMA.S_oeis_a114534
