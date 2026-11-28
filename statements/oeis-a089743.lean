import Mathlib

/-!
# A089743: Numbers that are the leading digits of a palindromic prime.

Source: https://oeis.org/A089743
Credit: @Solfanbtc

A palindromic prime is a prime whose decimal digit string reads the same backwards. A number
`m ≥ 1` begins (is the leading digits of) `p` when the decimal string of `m` is a prefix of the
decimal string of `p`, i.e. `p / 10^j = m` for some `j`. Likewise `m` begins with the digit `d`
(`1 ≤ d ≤ 9`) when `m / 10^j = d` for some `j`.

Conjecture (entry comment): every number beginning with 1, 3, 7 or 9 begins infinitely many
palindromic primes. (A palindromic prime other than 2 and 5 with leading digit 2, 4, 5, 6 or 8
would end in that digit, which is why only 1, 3, 7, 9 are conjectured.) The case `m = 1`
already implies that there are infinitely many palindromic primes, which is open.
-/

namespace OMA.S_oeis_a089743

/-- `n` is a decimal palindrome. -/
def IsPalindrome (n : ℕ) : Prop := (Nat.digits 10 n).reverse = Nat.digits 10 n

/-- Conjecture: every number whose leading digit is 1, 3, 7 or 9 is the leading block of digits
of infinitely many palindromic primes. -/
theorem main : ∀ m d : ℕ, d ∈ ({1, 3, 7, 9} : Finset ℕ) → (∃ j : ℕ, m / 10 ^ j = d) →
    {p : ℕ | p.Prime ∧ IsPalindrome p ∧ ∃ j : ℕ, p / 10 ^ j = m}.Infinite := by
  sorry

end OMA.S_oeis_a089743
