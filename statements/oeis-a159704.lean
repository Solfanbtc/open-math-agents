import Mathlib

/-!
# A159704: Number of different pairs of primes p,q such that : p<q, p is a cousin prime of p-4 or p+4 and q is a cousin prime of q-4 or q+4, 2*n=p+q.

Source: https://oeis.org/A159704
Credit: @Solfanbtc

Claim (entry comment): for n > 5573 there is at least one such pair of primes with p + q = 2n,
i.e. a(n) ≥ 1.

Convention: the data uses a slightly stricter count than the name. Read literally, the name gives
a(10) = 2 (pairs 3 + 17 and 7 + 13) and a(9) = 1 (7 + 11), but the listed values are a(9) = 0 and
a(10) = 1. A python check shows that all 34 listed terms are reproduced exactly when (i) the prime
3 is not counted as a member of a cousin pair and (ii) pairs with q - p = 4 (p, q themselves a
cousin pair) are excluded. The statement uses this convention, since it is what a(n) counts; it
implies the literal reading of the name. Both readings have their last failure at n = 5573 among
n < 2·10^5, matching the entry's threshold.

Formally: a member is a prime p ≠ 3 with p - 4 or p + 4 prime (p - 4 only when p ≥ 4). For every
n > 5573 there are members p < q with p + q = 2n and q - p ≠ 4.
-/

namespace OMA.S_oeis_a159704

/-- p is a member of a cousin prime pair (p ≠ 3, as in the data). -/
def IsMember (p : ℕ) : Prop := p.Prime ∧ p ≠ 3 ∧ ((4 ≤ p ∧ (p - 4).Prime) ∨ (p + 4).Prime)

theorem main : ∀ n : ℕ, 5573 < n →
    ∃ p q : ℕ, p < q ∧ p + q = 2 * n ∧ q - p ≠ 4 ∧ IsMember p ∧ IsMember q := by
  sorry

end OMA.S_oeis_a159704
