import Mathlib

/-!
# A103786: a(n) is the minimum k that makes primorial P(n)/A019565(k)+A019565(k) prime, k>=0, n>0.

Source: https://oeis.org/A103786
Credit: @Solfanbtc

`P(n)` is the product of the first `n` primes, and `A019565(k)` is the product of the primes
`prime(i+1)` over the binary digits `i` of `k` that are 1. Since the quotient
`P(n)/A019565(k)` must be an integer (the Mathematica program stops as soon as it is not, i.e.
at `k = 2^n`), `k` runs over `0 ≤ k < 2^n`, and `A019565(k)` then runs exactly over the
divisors `d` of `P(n)` (all squarefree products of the first `n` primes).

Conjecture (Lei Zhou, entry comment): the sequence is defined for all `n ≥ 1`, i.e. for every
`n ≥ 1` some divisor `d` of `P(n)` makes `P(n)/d + d` prime. This is the form stated, with
`P(n) = primorial (prime n)` and `prime n = Nat.nth Nat.Prime (n - 1)`.
-/

namespace OMA.S_oeis_a103786

/-- `P(n)`, the product of the first `n` primes. -/
noncomputable def P (n : ℕ) : ℕ := primorial (Nat.nth Nat.Prime (n - 1))

/-- Conjecture: for every `n ≥ 1` some divisor `d` of `P(n)` makes `P(n)/d + d` prime. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ d : ℕ, d ∣ P n ∧ (P n / d + d).Prime := by
  sorry

end OMA.S_oeis_a103786
