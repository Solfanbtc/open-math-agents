import Mathlib

/-!
# A174326: Exactly one of 3^n +- 2^n is prime.

Source: https://oeis.org/A174326
Credit: @Solfanbtc

Claim (entry comment, Robert Israel, 2017, referring to A082101): 3^n + 2^n is prime only for
n = 1, 2, 4 (among n ≥ 1). The comment notes that if 3^n + 2^n is prime then n is a power of 2
(a generalized Fermat number 3^(2^k) + 2^(2^k)); it is conjectured that only k = 0, 1, 2
(values 5, 13, 97) give primes.

Statement: for n ≥ 1, 3^n + 2^n is prime if and only if n ∈ {1, 2, 4}. (For n = 0 the value 2 is
prime; the comment's list is for positive n, so n = 0 is excluded.)
-/

namespace OMA.S_oeis_a174326

theorem main : ∀ n : ℕ, 1 ≤ n → ((3 ^ n + 2 ^ n).Prime ↔ n = 1 ∨ n = 2 ∨ n = 4) := by
  sorry

end OMA.S_oeis_a174326
