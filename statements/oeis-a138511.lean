import Mathlib

/-!
# A138511: Semiprimes where the larger prime factor is greater than the square of the smaller prime factor, short: semiprimes p*q, p^2 < q.

Source: https://oeis.org/A138511
Credit: @Solfanbtc

A138511: the semiprimes `p q` with primes `p < q` and `p^2 < q`: 10, 14, 22, 26, 33, ...

The entry's conditional claim (A. Karttunen, 2014): assuming that A054272(n), the number of
primes in `[prime(n), prime(n)^2]`, is nondecreasing (implied for example by Legendre's or
Brocard's conjecture), these are exactly the semiprimes of the sieve array A083221 lying "above
the line A251719": a semiprime at position (row, col) of A083221 is in A138511 iff
`row < A251719(col)`, and the semiprimes at `row ≥ A251719(col)` are in the complementary
sequence A251728.

Definitions (all indices from 1): A083221(r, c) is the `c`-th integer `≥ 2` whose least prime
factor is `prime(r)` (row `r` of the sieve of Eratosthenes); A250474(r) = A054272(r) + 2 (the
column of the first cube in row `r`); A251719(c) is the least `k` with A250474(k) > c.
`main` states the claim as an implication from the monotonicity hypothesis. python3: A054272
and A251719 reproduce their data, and the equivalence holds for rows `r ≤ 11`, columns
`c ≤ 1500`.
-/

namespace OMA.S_oeis_a138511

/-- `prime(n)`, `n ≥ 1`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A083221(r, c): the `c`-th integer `≥ 2` with least prime factor `prime(r)`. -/
noncomputable def sieve (r c : ℕ) : ℕ :=
  Nat.nth (fun x => 2 ≤ x ∧ x.minFac = prime r) (c - 1)

/-- A054272(n): the number of primes in `[prime(n), prime(n)^2]`. -/
noncomputable def A054272 (n : ℕ) : ℕ :=
  ((Finset.Icc (prime n) (prime n ^ 2)).filter Nat.Prime).card

/-- A251719(c): the least `k ≥ 1` with A054272(k) + 2 > c. -/
noncomputable def A251719 (c : ℕ) : ℕ := sInf {k : ℕ | 1 ≤ k ∧ c < A054272 k + 2}

/-- `x` is a semiprime. -/
def IsSemiprime (x : ℕ) : Prop := x.primeFactorsList.length = 2

/-- `x` is a term of A138511. -/
def InA138511 (x : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p ^ 2 < q ∧ x = p * q

/-- Karttunen's claim: if A054272 is nondecreasing, a semiprime in the sieve array is in A138511
iff it lies above the line A251719. -/
theorem main : (∀ n : ℕ, 1 ≤ n → A054272 n ≤ A054272 (n + 1)) →
    ∀ r c : ℕ, 1 ≤ r → 1 ≤ c → IsSemiprime (sieve r c) →
      (InA138511 (sieve r c) ↔ r < A251719 c) := by
  sorry

end OMA.S_oeis_a138511
