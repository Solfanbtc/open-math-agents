import Mathlib

/-!
# A158787: a(n) = position of n in A076991.

Source: https://oeis.org/A158787 (OEIS Foundation, CC BY-SA 4.0). A076991: a(1) = 1, a(2) = 2,
a(n) = smallest positive integer not occurring earlier such that the sum of three successive terms
is a square.
Credit: @Solfanbtc

Conjecture (OEIS): A076991 is conjectured to be a permutation of the positive integers (which is
what makes A158787, the position of n in A076991, well defined for every n).

Formalization notes.
* A076991 is given by its greedy specification (offset 1): a(1) = 1, a(2) = 2 and, for n ≥ 3,
  a(n) is the least positive integer not among a(1), ..., a(n-1) with a(n-2) + a(n-1) + a(n) a
  perfect square. Such a number always exists (take m = k^2 - a(n-2) - a(n-1) for k large), so
  the specification determines the sequence uniquely.
* "Permutation of the positive integers": n ↦ a(n), n ≥ 1, is a bijection onto the positive
  integers.
* Python: the rule reproduces the 25 listed terms of A076991, and its first 20000 terms contain
  every integer below 16470.
-/

namespace OMA.S_oeis_a158787

/-- The specification of A076991. -/
def IsA076991 (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ a 2 = 2 ∧ ∀ n, 3 ≤ n →
    0 < a n ∧ (∀ m, 1 ≤ m → m < n → a m ≠ a n) ∧ IsSquare (a (n - 2) + a (n - 1) + a n) ∧
    ∀ k, 0 < k → k < a n → (∀ m, 1 ≤ m → m < n → a m ≠ k) →
      ¬ IsSquare (a (n - 2) + a (n - 1) + k)

theorem main : ∀ a : ℕ → ℕ, IsA076991 a → Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a158787
