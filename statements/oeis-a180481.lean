import Mathlib

/-!
# A180481: The smallest prime q > p = prime(n) such that p*(q-p)+q, p*(q-p)-q, q*(q-p)+p and q*(q-p)-p are simultaneously prime, or 0 if no such q exists.

Source: https://oeis.org/A180481
Credit: @Solfanbtc

Claims (entry comment), stated together:
1. a(n) > 0 for all n, i.e. for every prime p there is a prime q > p with p(q-p)+q, p(q-p)-q,
   q(q-p)+p and q(q-p)-p all prime;
2. for infinitely many n, a(n) = prime(n+1), i.e. the next prime q after p = prime(n) already has
   this property (it is then the smallest such q).

Conventions: prime(n) is the n-th prime (`Nat.nth Nat.Prime (n - 1)`). The expressions are taken
in ℕ; for q > p ≥ 2 they are all positive except possibly p(q-p) - q, and a negative value cannot
be prime, so its truncation to 0 (not prime) matches the intended meaning. A python check
reproduces the 17 listed terms 11, 23, 11, 67, 3119, ...; examples for claim 2 from the entry:
p = 23, 541, 3631, ...
-/

namespace OMA.S_oeis_a180481

/-- q works for p. -/
def Good (p q : ℕ) : Prop :=
  (p * (q - p) + q).Prime ∧ (p * (q - p) - q).Prime ∧ (q * (q - p) + p).Prime ∧
    (q * (q - p) - p).Prime

theorem main :
    (∀ p : ℕ, p.Prime → ∃ q : ℕ, q.Prime ∧ p < q ∧ Good p q) ∧
    {n : ℕ | Good (Nat.nth Nat.Prime n) (Nat.nth Nat.Prime (n + 1))}.Infinite := by
  sorry

end OMA.S_oeis_a180481
