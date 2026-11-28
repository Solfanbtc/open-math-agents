import Mathlib

/-!
# A100380: a(n) = least k such that prime(n) + A002110(k) is prime.

Source: https://oeis.org/A100380
Credit: @Solfanbtc

`p(i)` is the `i`-th prime and `p(k)# = A002110(k)` is the product of the first `k` primes,
with `p(0)# = 1` (the sequence uses `k = 0`: `a(1) = 0` since `2 + 1 = 3` is prime).

Conjecture (Pierre Cami, OEIS %C): every prime number can be written as `± p(n) ∓ p(k)#`.
Reading: the signs are opposite, so every prime `q` equals `p(n) - p(k)#` or `p(k)# - p(n)`
for some prime `p(n)` and some `k ≥ 0`. This is what the sequence suggests: `a(n)` exists iff
`prime(n) = q - p(k)#` with `q = prime(n) + p(k)#` prime. The entry's own definition presupposes
the stronger claim that a(n) exists for every n, giving every prime the form
`p(n) - p(k)#`. The comment allows both signs, and that is what is stated here.
-/

namespace OMA.S_oeis_a100380

/-- `p(k)#`, the product of the first `k` primes (A002110), `p(0)# = 1`. -/
noncomputable def primorialFirst (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

theorem main : ∀ q : ℕ, q.Prime → ∃ p k : ℕ, p.Prime ∧
    ((q : ℤ) = p - primorialFirst k ∨ (q : ℤ) = primorialFirst k - p) := by
  sorry

end OMA.S_oeis_a100380
