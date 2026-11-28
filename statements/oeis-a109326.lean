import Mathlib

/-!
# A109326: Smallest positive number that requires n steps to be represented as a sum of palindromes using the greedy algorithm.

Source: https://oeis.org/A109326
Credit: @Solfanbtc

Greedy algorithm (A088601, A261424): replace `m` by `m - P(m)`, `P(m)` the largest (decimal)
palindrome `≤ m`, until a palindrome is reached; the number of steps of `m ≥ 1` is the number of
palindromes used, `1 +` the number of subtractions. `a(n)` is the least `m ≥ 1` needing `n` steps.
Checked with python: the least `m` with `1, …, 5` steps are `1, 10, 21, 1022, 101023`, as in %S.

Conjecture (M. F. Hasler, 2015, in the entry): for `n > 2`,
`a(n) = Σ_{k=0}^{n-3} 10^(2^k + 1) + n - 82` (this gives `21, 1022, 101023, 1000101024` for
`n = 3..6`, agreeing with %S); in particular `a(n)` exists for every `n`. Stated as: this value
is the least positive integer needing exactly `n` steps.
-/

namespace OMA.S_oeis_a109326

/-- Decimal palindromes. -/
def IsPal (m : ℕ) : Prop := (Nat.digits 10 m).reverse = Nat.digits 10 m

/-- The largest palindrome `≤ m`. -/
noncomputable def P (m : ℕ) : ℕ := sSup {p : ℕ | p ≤ m ∧ IsPal p}

/-- The number of steps of the greedy algorithm on `m ≥ 1`. -/
noncomputable def steps (m : ℕ) : ℕ := sInf {k : ℕ | IsPal ((fun x => x - P x)^[k] m)} + 1

/-- Hasler's formula for the least number needing `n` greedy steps. -/
theorem main : ∀ n : ℕ, 3 ≤ n →
    IsLeast {m : ℕ | 0 < m ∧ steps m = n}
      ((∑ k ∈ Finset.range (n - 2), 10 ^ (2 ^ k + 1)) + n - 82) := by
  sorry

end OMA.S_oeis_a109326
