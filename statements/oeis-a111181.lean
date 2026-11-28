import Mathlib

/-!
# A111181: a(n) = prime(n) - pi(n).

Source: https://oeis.org/A111181
Credit: @Solfanbtc

`a(n) = prime(n) - pi(n)` for `n ≥ 1` (offset 1), where `prime(n)` is the `n`-th prime
(`Nat.nth Nat.Prime (n - 1)`) and `pi` is the prime counting function.

Conjecture (Cino Hilliard, entry comment): for every `k = 1, 2, ...` there is an `x` with
`a(x+1) - a(x) = k` (the comment adds that `x` becomes large when `k > 70`).
Here `a(x+1) - a(x) = (prime(x+1) - prime(x)) - [x+1 is prime]`. A python check over the primes
below `3 * 10^7` finds every `k ≤ 116` and reproduces the listed terms.
-/

namespace OMA.S_oeis_a111181

/-- `a(n) = prime(n) - pi(n)`, as an integer. -/
noncomputable def a (n : ℕ) : ℤ := (Nat.nth Nat.Prime (n - 1) : ℤ) - (Nat.primeCounting n : ℤ)

/-- Conjecture: every positive integer occurs as a difference `a(x+1) - a(x)`, `x ≥ 1`. -/
theorem main : ∀ k : ℕ, 1 ≤ k → ∃ x : ℕ, 1 ≤ x ∧ a (x + 1) - a x = k := by
  sorry

end OMA.S_oeis_a111181
