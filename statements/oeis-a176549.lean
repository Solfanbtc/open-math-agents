import Mathlib

/-!
# A176549: Primes of the form 2*n^2+6*n+1.

Source: https://oeis.org/A176549
Credit: @Solfanbtc

A176549 lists the primes of the form `2n^2 + 6n + 1` (`n ≥ 0`): 37, 109, 541, 757, 1009, ...

Conjecture (OEIS A176549): `2^a(n) - 1` is not prime; in other words, these primes are included in
A054723 (primes `p` with `2^p - 1` composite). We state: for every `n` such that
`p = 2n^2 + 6n + 1` is prime, `2^p - 1` is not prime.
Python3 (Lucas–Lehmer): true for all such `p < 12000`.
-/

namespace OMA.S_oeis_a176549

/-- The conjecture of A176549. -/
theorem main : ∀ n : ℕ, (2 * n ^ 2 + 6 * n + 1).Prime → ¬ (2 ^ (2 * n ^ 2 + 6 * n + 1) - 1).Prime := by
  sorry

end OMA.S_oeis_a176549
