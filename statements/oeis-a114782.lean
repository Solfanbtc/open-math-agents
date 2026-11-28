import Mathlib

/-!
# A114782: Smallest prime of the form 10^k + prime(n), k >= d, the number of digits in prime(n). 0 if no such primes exist. a(n) = 0 if prime(n) + 1 == 0 (mod 3).

Source: https://oeis.org/A114782
Credit: @Solfanbtc

For `p = prime(n)` with `d` decimal digits, `a(n)` is the least prime `10^k + p` with `k ≥ d`, or 0
if there is none. If `p ≡ 2 (mod 3)` then `3 ∣ 10^k + p > 3` for every `k`, so `a(n) = 0`.

Conjecture (in the entry): `a(n) = 0` iff `prime(n) + 1 ≡ 0 (mod 3)`; i.e. for every prime `p`,
some `10^k + p` with `k ≥ d` is prime iff `p + 1 ≢ 0 (mod 3)`. (`p = 2` and `p = 5` are in the
case `p + 1 ≡ 0 (mod 3)`; for them `10^k + p` is also divisible by `p`.)

python3 (strong probable prime tests) reproduces the 62 listed terms, and finds a suitable
`k < 400` for every prime `p < 3000` with `p ≢ 2 (mod 3)` except `p = 2971`, for which no
`k < 400` works (no covering set by primes below 2000 was found: the exponents `k ≡ 0 (mod 6)`
are not covered).
-/

namespace OMA.S_oeis_a114782

/-- Conjecture: `10^k + p` is prime for some `k ≥ (number of digits of p)` iff `p + 1 ≢ 0 (mod 3)`. -/
theorem main : ∀ p : ℕ, p.Prime →
    ((∃ k : ℕ, (Nat.digits 10 p).length ≤ k ∧ (10 ^ k + p).Prime) ↔ ¬ (p + 1) % 3 = 0) := by
  sorry

end OMA.S_oeis_a114782
