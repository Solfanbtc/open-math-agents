import Mathlib

/-!
# A113459: Least number that begins an arithmetic progression of n numbers with the same prime signature.

Source: https://oeis.org/A113459
Credit: @Solfanbtc

`a(n)` is the least positive integer `m` such that, for some common difference `d ≥ 1`, the `n`
numbers `m, m+d, ..., m+(n-1)d` all have the same prime signature (the multiset of exponents in
the prime factorization). The difference must be positive: otherwise every `a(n)` would be 1,
while the data has `a(2) = 2`. Also `m ≥ 1` (the factorization of `0` is empty, like that of 1).

Conjecture (David Wasserman, Jan 08 2006): for `n > 1`, `a(n) = A007918(n)`, the least prime
`≥ n`. N. J. A. Sloane disagrees in a comment: he expects `a(n)` to drop below A007918(n) for
large `n`. So a disproof of `main` is as welcome as a proof.

A brute-force python check reproduces the data for `n ≤ 7`.
-/

namespace OMA.S_oeis_a113459

/-- The prime signature of `m`: the multiset of exponents of its prime factorization. -/
def signature (m : ℕ) : Multiset ℕ := m.primeFactors.val.map fun p => m.factorization p

/-- `m` begins an arithmetic progression of `n` numbers with the same prime signature. -/
def Begins (n m : ℕ) : Prop :=
  1 ≤ m ∧ ∃ d : ℕ, 1 ≤ d ∧ ∀ i < n, signature (m + i * d) = signature m

/-- Wasserman's conjecture: for `n > 1`, `a(n)` is the least prime `p ≥ n`. -/
theorem main : ∀ n p : ℕ, 2 ≤ n → p.Prime → n ≤ p → (∀ q : ℕ, q.Prime → n ≤ q → p ≤ q) →
    IsLeast {m : ℕ | Begins n m} p := by
  sorry

end OMA.S_oeis_a113459
