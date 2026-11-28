import Mathlib

/-!
# A174681: Half-sums (averages) of two primes with prime subscripts.

Source: https://oeis.org/A174681
Credit: @Solfanbtc

Claim (entry comment, the "PIP-Goldbach Conjecture"): every sufficiently large even number can be
represented as the sum of two primes with prime subscripts.

Conventions: a prime with prime subscript (prime-indexed prime, A006450) is prime(prime(i)) for
i ≥ 1, with prime(1) = 2, i.e. a prime whose index in the list of primes is itself prime: 3, 5,
11, 17, 31, ... The two summands may be equal (the entry's examples use 3 + 3 and 5 + 5).
"Sufficiently large": there is N such that every even m ≥ N is such a sum. The entry reports a
computation showing that any further even exception must exceed 2·2907940.
-/

namespace OMA.S_oeis_a174681

/-- prime(k), 1-indexed. -/
noncomputable def prime (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- p is a prime with prime subscript. -/
def IsPIP (p : ℕ) : Prop := ∃ i : ℕ, 1 ≤ i ∧ p = prime (prime i)

theorem main : ∃ N : ℕ, ∀ m : ℕ, N ≤ m → Even m → ∃ p q : ℕ, IsPIP p ∧ IsPIP q ∧ p + q = m := by
  sorry

end OMA.S_oeis_a174681
