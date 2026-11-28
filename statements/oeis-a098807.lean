import Mathlib

/-!
# A098807: Numbers k such that there exists a prime p for which p - k and p + k are also prime.

Source: https://oeis.org/A098807
Credit: @Solfanbtc

`k ≥ 1` is a term iff there is a prime `p` with `p - k` and `p + k` also prime (e.g. `k = 8`:
`3, 11, 19`). (`k = 0` would trivially qualify; the sequence consists of positive integers.)

The entry (Robert Israel, Mar 16 2026) makes three claims:
1. all terms are even;
2. Dickson's conjecture implies that all multiples of 6 are terms;
3. an even number `k` not divisible by 3 is a term iff `k + 3` and `2k + 3` are primes.
Claims 1 and 3 are stated here (they are elementary results recorded in the entry; the reason
for 3 is that one of `p - k, p, p + k` is divisible by 3, so `p - k = 3`). Claim 2 is not
stated: its conclusion is a special case of Dickson's conjecture, already stated upstream as
`dickson_conjecture` (FormalConjectures/Wikipedia/Dickson.lean).
Checked with python3: claims 1 and 3 hold for all `k < 700`, and the terms below 211 agree
with the data.
-/

namespace OMA.S_oeis_a098807

/-- `k` is a term of A098807. -/
def IsTerm (k : ℕ) : Prop :=
  0 < k ∧ ∃ p : ℕ, p.Prime ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime

/-- Israel's claims: all terms are even, and for even `k` with `3 ∤ k`, `k` is a term iff
`k + 3` and `2k + 3` are prime. -/
theorem main :
    (∀ k : ℕ, IsTerm k → Even k) ∧
    (∀ k : ℕ, 0 < k → Even k → ¬ 3 ∣ k →
      (IsTerm k ↔ (k + 3).Prime ∧ (2 * k + 3).Prime)) := by
  sorry

end OMA.S_oeis_a098807
