import Mathlib

/-!
# A133154: a(n) is the smallest m<=p-1 such that p-1 is the only value of j in 1<=j<=2p for which m^j+j==0 (mod p), where p is the n-th prime.

Source: https://oeis.org/A133154
Credit: @Solfanbtc

For a prime `p` and `1 ≤ m ≤ p - 1`, `j = p - 1` always satisfies `m^j + j ≡ 1 - 1 ≡ 0 (mod p)`
(Fermat). `a(n)` is the least such `m` for which no other `j` with `1 ≤ j ≤ 2p` satisfies
`m^j + j ≡ 0 (mod p)`, `p` the `n`-th prime, or 0 if there is none: 0, 0, 0, 2, 7, 11, 2, ...
(python3 reproduces the 61 terms checked, and finds `a = 0` only for `p = 2, 3, 5` among
`p < 3000`).

Conjecture (A. Granville, in the entry): "For some n with 1<=n<=p-1, there does not exist a
value of j, with 1 <= j <= 2p, other than j=p-1, for which n^j+j == 0 (mod p)." The entry
reports it verified "for the primes between 5 and 10^5" and records that it fails for
`p = 2, 3, 5` (`a(1) = a(2) = a(3) = 0`); so `main` states it for primes `p ≥ 7`.
-/

namespace OMA.S_oeis_a133154

/-- Granville's conjecture, for primes `p ≥ 7`. -/
theorem main : ∀ p : ℕ, p.Prime → 7 ≤ p →
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ p - 1 ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 2 * p → j ≠ p - 1 → ¬ (p ∣ m ^ j + j) := by
  sorry

end OMA.S_oeis_a133154
