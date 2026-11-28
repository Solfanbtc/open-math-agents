import Mathlib

/-!
# A133604: Elements of A005282 that are also the sum of a pair of not necessarily distinct elements of A005282.

Source: https://oeis.org/A133604
Credit: @Solfanbtc

A005282 is the Mian-Chowla sequence: `a(1) = 1`, and `a(n+1)` is the least number greater than
`a(n)` such that all pairwise sums `a(i) + a(j)` (`i ≤ j ≤ n + 1`) are distinct:
1, 2, 4, 8, 13, 21, 31, ... A133604 lists the terms of A005282 that are a sum of two (not
necessarily distinct) terms: 2, 4, 8, 21, 66, ...

Conjecture (in the entry): 2, 4 and 8 are the only terms `n` with `n = 2 · A005282(k)` for some
`k` (such an `n` is automatically in A133604, as `a(k) + a(k)`). So `main` says: if a term of the
Mian-Chowla sequence is twice a term, it is 2, 4 or 8. python3: true for the first 400 terms.

`IsMianChowla` is the same characterization as in `OMA.S_oeis_a005282` (it determines `a(n)` for
every `n ≥ 1`).
-/

namespace OMA.S_oeis_a133604

/-- The terms `a 1, …, a n` have pairwise distinct sums `a i + a j` (`i ≤ j`). -/
def SumsDistinct (a : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i j k l : ℕ, 1 ≤ i → i ≤ j → j ≤ n → 1 ≤ k → k ≤ l → l ≤ n →
    a i + a j = a k + a l → i = k ∧ j = l

/-- `a` is the Mian-Chowla sequence A005282. -/
def IsMianChowla (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ ∀ n : ℕ, 1 ≤ n →
    IsLeast {m : ℕ | a n < m ∧ SumsDistinct (Function.update a (n + 1) m) (n + 1)} (a (n + 1))

/-- Conjecture: the only terms of A005282 that are twice a term are 2, 4 and 8. -/
theorem main : ∀ a : ℕ → ℕ, IsMianChowla a → ∀ i k : ℕ, 1 ≤ i → 1 ≤ k →
    a i = 2 * a k → a i = 2 ∨ a i = 4 ∨ a i = 8 := by
  sorry

end OMA.S_oeis_a133604
