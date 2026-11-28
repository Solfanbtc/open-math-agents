import Mathlib

/-!
# A360519: Let C consist of 1 together with all numbers with at least two distinct prime factors; this is the lexicographically earliest infinite sequence {a(n)} of distinct elements of C such that, for n>2, a(n) has a common factor with a(n-1) but not with a(n-2).

Source: https://oeis.org/A360519
Credit: @Solfanbtc

Claim (entry comment): the sequence is a permutation of C, i.e. every element of C (1 and every
number with at least two distinct prime factors) occurs exactly once.

Definition. The entry states, as a theorem, the greedy description: a(1) = 1, a(2) = 6, and for
n ≥ 3, a(n) is the smallest m not among a(1..n-1) such that (i) Ker(m) ∩ Ker(a(n-1)) ≠ ∅,
(ii) Ker(m) ∩ Ker(a(n-2)) = ∅ and (iii) Ker(m) \ Ker(a(n-1)) ≠ ∅, where Ker(k) is the set of primes
dividing k. Rather than building the sequence, the statement is about any `a : ℕ → ℕ` satisfying
this description (which determines a uniquely), so no existence argument is needed in the
definition. Distinctness holds by construction; the claim is that the set of values is exactly C.
A python run of the greedy rule reproduces the 23 listed terms, and its first 3000 terms contain
every element of C below 500.
-/

namespace OMA.S_oeis_a360519

/-- The membership set C: 1 and the numbers with at least two distinct prime factors. -/
def InC (k : ℕ) : Prop := k = 1 ∨ 2 ≤ k.primeFactors.card

/-- `a` follows the greedy rule of A360519 (indices from 1). -/
def IsA360519 (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ a 2 = 6 ∧ ∀ n, 3 ≤ n → IsLeast
    {m : ℕ | (∀ i, 1 ≤ i → i < n → a i ≠ m) ∧
      (m.primeFactors ∩ (a (n - 1)).primeFactors).Nonempty ∧
      Disjoint m.primeFactors (a (n - 2)).primeFactors ∧
      (m.primeFactors \ (a (n - 1)).primeFactors).Nonempty} (a n)

theorem main : ∀ a : ℕ → ℕ, IsA360519 a → ∀ k : ℕ, InC k ↔ ∃ n, 1 ≤ n ∧ a n = k := by
  sorry

end OMA.S_oeis_a360519
