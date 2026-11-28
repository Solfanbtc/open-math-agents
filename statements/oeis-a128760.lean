import Mathlib

/-!
# A128760: Number of ways to write n as the absolute difference of a power of 2 and a power of 3.

Source: https://oeis.org/A128760
Credit: @Solfanbtc

`a(n)` (offset 0) is the number of pairs `(i, j)` of nonnegative integers with `|2^i - 3^j| = n`
(e.g. `a(1) = 4`: `2^1 - 3^0`, `2^2 - 3^1`, `3^1 - 2^1`, `3^2 - 2^3`). Checked with python
(`i < 200`, `j < 130`): this reproduces every term of %S, and the only `n` found with `a(n) ≥ 2`
are `1, 5, 7, 13, 23`.

Conjecture (in the entry): there exists `c ≥ 23` such that `a(n) < 2` for all `n > c`, i.e. only
finitely many `n` have two representations. (This is of Pillai type: `3^x - 2^y = c` has at most
one solution for `|c| > 13`, by work going back to Pillai and settled by Stroeker and Tijdeman,
1982; the mixed case `2^a - 3^b = 3^c - 2^d` is an S-unit equation with finitely many solutions.)
-/

namespace OMA.S_oeis_a128760

/-- `a(n)`: the number of `(i, j)` with `|2^i - 3^j| = n`. -/
noncomputable def a (n : ℕ) : ℕ := {ij : ℕ × ℕ | |(2 : ℤ) ^ ij.1 - 3 ^ ij.2| = n}.ncard

/-- Eventually every `n` has fewer than two representations. -/
theorem main : ∃ c : ℕ, 23 ≤ c ∧ ∀ n : ℕ, c < n → a n < 2 := by
  sorry

end OMA.S_oeis_a128760
