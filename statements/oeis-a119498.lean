import Mathlib

/-!
# A119498: Consider the sign of A067276: determinant of n X n matrix containing the first n^2 primes in increasing order; then a(n) = 0 if negative and 1 if positive.

Source: https://oeis.org/A119498
Credit: @Solfanbtc

A067276(n) is the determinant of the `n × n` matrix whose rows are consecutive blocks of the
first `n^2` primes in increasing order (row `i`, column `j`: the `(n·i + j + 1)`-st prime,
0-indexed `i, j`). The column-major arrangement is the transpose and has the same determinant.
E.g. `det [[2, 3], [5, 7]] = -1`. A119498(n) (offset 1) is 1 if that determinant is positive and
0 otherwise. This follows the Mathematica program `Sign[...] /. -1 -> 0`, which also sends a
zero determinant to 0. Data: 1, 0, 0, 1, 0, 0, 0, 1, 1, ... (recomputed in Python with exact
determinants for `n ≤ 29`, matching).

Conjecture (R. G. Wilson v, OEIS %C): this sequence never cycles. Stated as: it is not
eventually periodic.
-/

namespace OMA.S_oeis_a119498

/-- The `n × n` matrix of the first `n^2` primes, row by row. -/
noncomputable def M (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => (Nat.nth Nat.Prime (n * i + j) : ℤ)

/-- A119498(n): 1 if `det (M n) > 0`, else 0. -/
noncomputable def a (n : ℕ) : ℕ := if 0 < (M n).det then 1 else 0

theorem main : ¬ ∃ N T : ℕ, 0 < T ∧ ∀ n ≥ N, a (n + T) = a n := by
  sorry

end OMA.S_oeis_a119498
