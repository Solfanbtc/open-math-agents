import Mathlib

/-!
# A174031: The smallest integer k>0 such that the double-concatenation prime(n) // prime(n+1) // k is a prime number.

Source: https://oeis.org/A174031
Credit: @Solfanbtc

Claim (entry comment): 1 appears infinitely often, i.e. for infinitely many n the decimal
concatenation prime(n) // prime(n+1) // 1 is prime (then k = 1 is the smallest k > 0).

Conventions: prime(1) = 2 (`Nat.nth Nat.Prime (n - 1)`); "//" is decimal concatenation:
x // y = x·10^d + y with d the number of decimal digits of y, so prime(n) // prime(n+1) // 1 =
(prime(n)·10^d + prime(n+1))·10 + 1 with d the number of digits of prime(n+1). A python check
reproduces the 29 listed terms 3, 3, 1, 19, 1, 1, ... (a(3) = 1: 571 is prime).
-/

namespace OMA.S_oeis_a174031

/-- Decimal concatenation x // y. -/
def concat (x y : ℕ) : ℕ := x * 10 ^ (Nat.digits 10 y).length + y

/-- prime(n), 1-indexed. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

theorem main : {n : ℕ | 1 ≤ n ∧ (concat (concat (prime n) (prime (n + 1))) 1).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a174031
