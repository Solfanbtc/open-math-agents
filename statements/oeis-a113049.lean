import Mathlib

/-!
# A113049: Triangle of sums of Jacobsthal numbers related to binomial(4n,n)/(3n+1) mod 4.

Source: https://oeis.org/A113049
Credit: @Solfanbtc

`J` is the Jacobsthal sequence A001045 (`J 0 = 0`, `J 1 = 1`, `J (n+2) = J (n+1) + 2 J n`).
The triangle is `T(n, k) = J(2n+3) + 2 J(2k)` for `0 ≤ k ≤ n`: 3; 11, 13; 43, 45, 53; ...
(the example row `683, 685, 693, 725, 683` of the entry has a typo, the formula and the data give
853 as its last term). A113048(n) is `binomial(4n, n)/(3n+1) mod 4` (`binomial(4n, n)/(3n+1)` is
an integer, the number of quaternary trees, A002293).

Conjecture (P. Barry, in the entry): A113048(n) = 2 only if `n = T(i, j)` for some `0 ≤ j ≤ i`.
python3: the data of the triangle is reproduced, and for `n < 6000` A113048(n) = 2 holds exactly
when `n` is a term of the triangle (so the converse holds there too; only the stated direction is
claimed).
-/

namespace OMA.S_oeis_a113049

/-- The Jacobsthal numbers A001045. -/
def J : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => J (n + 1) + 2 * J n

/-- The triangle A113049, `T(n, k) = J(2n+3) + 2 J(2k)` (for `k ≤ n`). -/
def T (n k : ℕ) : ℕ := J (2 * n + 3) + 2 * J (2 * k)

/-- A113048(n) = binomial(4n, n)/(3n+1) mod 4. -/
def A113048 (n : ℕ) : ℕ := (Nat.choose (4 * n) n / (3 * n + 1)) % 4

/-- Conjecture: A113048(n) = 2 only if `n` is a term `T(i, j)`, `j ≤ i`, of the triangle. -/
theorem main : ∀ n : ℕ, A113048 n = 2 → ∃ i j : ℕ, j ≤ i ∧ n = T i j := by
  sorry

end OMA.S_oeis_a113049
