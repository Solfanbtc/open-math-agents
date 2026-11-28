import Mathlib

/-!
# A282585: Number of ways to write n as an ordered sum of 3 squarefree palindromes (A071251).

Source: https://oeis.org/A282585
Credit: @Solfanbtc

A squarefree palindrome (A071251) is a positive squarefree integer whose decimal representation is
a palindrome: 1, 2, 3, 5, 6, 7, 11, 22, 33, 55, ... `a(n)` counts the ordered triples of squarefree
palindromes with sum `n`.

Conjectures (OEIS A282585), stated together:
1. `a(n) > 0` for all sufficiently large `n`: every large `n` is a sum of 3 squarefree palindromes;
2. every number `> 3` is a sum of 4 squarefree palindromes.
Python3 reproduces the listed terms; below 60000 the last `n` with `a(n) = 0` is 4975, and every
`4 ≤ n < 60000` is a sum of 4 squarefree palindromes.
-/

namespace OMA.S_oeis_a282585

/-- `n` is a squarefree palindrome (positive, squarefree, decimal palindrome). -/
def IsSqfPal (n : ℕ) : Prop :=
  0 < n ∧ Squarefree n ∧ (Nat.digits 10 n).reverse = Nat.digits 10 n

/-- Both conjectures of A282585. -/
theorem main :
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ x y z : ℕ, IsSqfPal x ∧ IsSqfPal y ∧ IsSqfPal z ∧
      x + y + z = n) ∧
    (∀ n : ℕ, 3 < n → ∃ x y z w : ℕ, IsSqfPal x ∧ IsSqfPal y ∧ IsSqfPal z ∧ IsSqfPal w ∧
      x + y + z + w = n) := by
  sorry

end OMA.S_oeis_a282585
