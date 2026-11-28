import Mathlib

/-!
# A128608: a(n)=sigma(A128607(n)), where A128607(n) is the sequence of perfect (or pure) powers such that a(n) is a perfect power.

Source: https://oeis.org/A128608
Credit: @Solfanbtc

`egcd(m)` is the gcd of the exponents in the prime factorization of `m`, so `m > 1` is a
perfect power iff `egcd(m) ≥ 2`. A128607 lists 1 and the perfect powers `m` such that `σ(m)` is
also a perfect power, and A128608 lists the values `σ(m)`.

Conjecture II (W. Kehowski, entry comment): `egcd(A128608(n)) = 2` for all `n ≠ 11`. The
exception is `σ(1857437604) = 5168743489 = 7^3 13^3 19^3`, where
`1857437604 = 2^2 3^2 11^2 653^2`. The index 11 refers to the indexing at the time of the
comment: the term 1 was later prepended (Z. Seidov, 2016), and 1857437604 is now A128607(12).
So the conjecture is stated without indices: for every perfect power `m ≠ 1857437604` such that
`σ(m)` is a perfect power, `egcd(σ(m)) = 2`. (The term 1, with `σ(1) = 1`, is not a perfect
power `> 1` and is left out, as in the comment's intent.) A python check over all 25 listed terms
of A128607 confirms that 1857437604 is the only exception among them.
-/

namespace OMA.S_oeis_a128608

/-- `egcd(m)`: the gcd of the exponents in the prime factorization of `m` (0 for `m = 1`). -/
def egcd (m : ℕ) : ℕ := m.primeFactors.gcd m.factorization

/-- Kehowski's Conjecture II: if `m` and `σ(m)` are perfect powers and `m ≠ 1857437604`,
then `σ(m)` has `egcd` exactly 2. -/
theorem main : ∀ m : ℕ, 2 ≤ egcd m → 2 ≤ egcd (ArithmeticFunction.sigma 1 m) →
    m ≠ 1857437604 → egcd (ArithmeticFunction.sigma 1 m) = 2 := by
  sorry

end OMA.S_oeis_a128608
