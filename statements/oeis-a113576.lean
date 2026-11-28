import Mathlib

/-!
# A113576: Least (2n-1)-digit palindromic prime == 1 (mod 2n-1), or 0 if no such prime exists.

Source: https://oeis.org/A113576
Credit: @Solfanbtc

`a(n)` (offset 1) is the least prime with exactly `2n - 1` decimal digits that is a palindrome
and is `≡ 1 (mod 2n - 1)`, or 0 if there is none: 2, 151, 10301, 1008001, ... (for `n = 1`
every number is `≡ 1 (mod 1)`). python3 reproduces the 15 listed terms.

Conjecture (in the entry): no term is zero, i.e. for every `n ≥ 1` such a prime exists.
-/

namespace OMA.S_oeis_a113576

/-- `p` is a decimal palindrome. -/
def IsPalindrome (p : ℕ) : Prop := (Nat.digits 10 p).reverse = Nat.digits 10 p

/-- Conjecture: for every `n ≥ 1` there is a `(2n-1)`-digit palindromic prime `≡ 1 (mod 2n-1)`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, p.Prime ∧ IsPalindrome p ∧
    (Nat.digits 10 p).length = 2 * n - 1 ∧ p ≡ 1 [MOD 2 * n - 1] := by
  sorry

end OMA.S_oeis_a113576
