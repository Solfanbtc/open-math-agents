import Mathlib

/-!
# A181741: Primes of the form 2^t-2^k-1, k>=1.

Source: https://oeis.org/A181741
Credit: @Solfanbtc

A181741 lists the primes of the form `2^t - 2^k - 1` with `k ≥ 1`: 3, 5, 7, 11, 13, 23, 29, ...
A081118 is the set of numbers `2^t - 2^k - 1` with `1 ≤ k < t`; A089633 the set of numbers having
no more than one 0 in their binary representation (numbers `2^t - 2^k - 1`, `0 ≤ k < t`, and 0).

Conjecture (R. J. Mathar, Nov 18 2010, OEIS A181741): the sequence "equals the intersection of
A000040 and A081118 or the intersection of A000040 and A089633".
Notes. The first equality holds by the definitions (for `k ≥ 1`, `2^t - 2^k - 1` is positive only
when `t > k`). The second needs a minimal fix: 2 is prime and in A089633 (binary `10`;
`2 = 2^2 - 2^0 - 1`) but not in A181741 (all its terms are odd), so we state it with 2 removed.
Both equalities are stated. (In `ℕ`, `2^t - 2^k - 1` is truncated at 0, which is not prime, so
truncation does not create spurious terms.)
-/

namespace OMA.S_oeis_a181741

/-- The terms of A181741. -/
def S : Set ℕ := {p | p.Prime ∧ ∃ t k : ℕ, 1 ≤ k ∧ p = 2 ^ t - 2 ^ k - 1}

/-- A081118 as a set. -/
def A081118 : Set ℕ := {x | ∃ t k : ℕ, 1 ≤ k ∧ k < t ∧ x = 2 ^ t - 2 ^ k - 1}

/-- A089633 as a set: at most one 0 in the binary representation. -/
def A089633 : Set ℕ := {x | (Nat.digits 2 x).count 0 ≤ 1}

/-- Mathar's conjecture (second part with 2 removed). -/
theorem main : S = {p | p.Prime} ∩ A081118 ∧ S = ({p | p.Prime} ∩ A089633) \ {2} := by
  sorry

end OMA.S_oeis_a181741
