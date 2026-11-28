import Mathlib

/-!
# A117770: Fibonacci numbers for which the product of the digits is also a Fibonacci number.

Source: https://oeis.org/A117770
Credit: @Solfanbtc

The terms are the Fibonacci numbers `F(n)` whose product of decimal digits
(`(Nat.digits 10 m).prod`) is a Fibonacci number. Every Fibonacci number containing a digit `0`
is a term (the product is `0 = F(0)`). Checked with python: this gives every term of %S, %T, %U.

Conjecture (Chai Wah Wu, 2016, in the entry): all terms `> 21` have a `0` digit, i.e. no
Fibonacci number `> 21` without a zero digit has a Fibonacci digit product.
Python: no counterexample among the first 5000 Fibonacci numbers.
-/

namespace OMA.S_oeis_a117770

/-- Every term `> 21` of A117770 has a zero digit. -/
theorem main : ∀ n : ℕ, 21 < Nat.fib n →
    (∃ k : ℕ, (Nat.digits 10 (Nat.fib n)).prod = Nat.fib k) → 0 ∈ Nat.digits 10 (Nat.fib n) := by
  sorry

end OMA.S_oeis_a117770
