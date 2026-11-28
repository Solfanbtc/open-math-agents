import Mathlib

/-!
# A166102: Odd numbers k such that A166100((k-1)/2)/k is not an integer.

Source: https://oeis.org/A166102
Credit: @Solfanbtc

A166100(n) is the sum of those `i` with `1 ≤ i ≤ 2n+1` and Jacobi symbol `J(i, 2n+1) = +1`.
A166102 lists the odd `k` for which `A166100((k-1)/2) / k` is not an integer, i.e.
`k ∤ Σ_{1 ≤ i ≤ k, J(i,k) = 1} i`: 3, 27, 75, 243, 363, 675, ...
A166103 lists the squares of A166104, the positive integers all of whose prime factors are in
A045410 (primes `≡ 3` or `5 (mod 6)`), including 1: 1, 9, 25, 81, 121, ...

Conjecture (OEIS A166102, checked for 92 terms): `A166102(n) = 3 · A166103(n)` for all `n`.
Both sequences are increasing, so this says the two sets coincide:
`{k odd : k ∤ Σ_{i ≤ k, J(i,k)=1} i} = {3 m^2 : m ≥ 1, every prime factor of m is ≡ 3 or 5 mod 6}`.
Python3 confirms the equality for `k < 12000`.
-/

namespace OMA.S_oeis_a166102

/-- `Σ_{1 ≤ i ≤ k, J(i, k) = 1} i` (A166100((k-1)/2) for odd `k`). -/
def jacSum (k : ℕ) : ℕ :=
  ∑ i ∈ (Finset.Icc (1 : ℕ) k).filter (fun i : ℕ => jacobiSym (i : ℤ) k = 1), i

/-- The conjectured characterization of A166102. -/
theorem main :
    {k : ℕ | Odd k ∧ ¬ k ∣ jacSum k} =
      {k : ℕ | ∃ m : ℕ, 1 ≤ m ∧ (∀ p ∈ m.primeFactors, p % 6 = 3 ∨ p % 6 = 5) ∧ k = 3 * m ^ 2} := by
  sorry

end OMA.S_oeis_a166102
