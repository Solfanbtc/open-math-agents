import Mathlib

/-!
# A175073: Primes q with result 1 under iterations of {r mod (max prime p < r)} starting at r = q.

Source: https://oeis.org/A175073
Credit: @Solfanbtc

Claim (entry comment): under this iteration procedure, all primes eventually yield either a 2 or
a 1 (after which the entry's convention continues with 0's, resp. -1's). Verified there for the
first 2 million primes.

Formalization. For r ≥ 3, the step is r ↦ r mod P(r), where P(r) is the largest prime below r; for
r ≤ 2 there is no prime below r and the procedure stops, so the step is taken as the identity
there (the entry's continuation conventions after 1 or 2 are irrelevant to the claim). The
statement: for every prime q, some iterate of q equals 1 or 2.

Remark (not used in the statement): the step strictly decreases r, and by Bertrand's postulate
r mod P(r) ≠ 0 (no prime lies strictly between P(r) and r, while r < 2P(r)), so the claim looks
elementary. It is stated as the entry states it.
-/

namespace OMA.S_oeis_a175073

/-- One step: r mod (largest prime < r) for r ≥ 3, and r itself for r ≤ 2. -/
noncomputable def step (r : ℕ) : ℕ :=
  if 3 ≤ r then r % Nat.nth Nat.Prime (Nat.primeCounting (r - 1) - 1) else r

theorem main : ∀ q : ℕ, q.Prime → ∃ k : ℕ, step^[k] q = 1 ∨ step^[k] q = 2 := by
  sorry

end OMA.S_oeis_a175073
