import Mathlib

/-!
# A141832: Integers n>1 such that A141822(n)=2.

Source: https://oeis.org/A141832 (OEIS Foundation, CC BY-SA 4.0). Related: A141822 (for n > 1,
the minimum over 1 ≤ k < n with gcd(k, n) = 1 of the largest partial quotient of the continued
fraction [0; c1, c2, ..., cm] of k/n), A141833, A141823, A195901 (the n > 1 with A141822(n) = 3,
4, 5 respectively).
Credit: @Solfanbtc

Conjecture (OEIS, Zaremba): A141823, A141833, A195901 and this sequence form a partition of the
integers > 1.

Formalization notes.
* The four sequences are the level sets {n > 1 | A141822(n) = v} for v = 2, 3, 4, 5, so they are
  automatically pairwise disjoint, and "they form a partition of the integers > 1" says exactly
  that A141822(n) ∈ {2, 3, 4, 5} for every n > 1. This is Zaremba's conjecture (A141822(n) ≤ 5,
  as stated in A141822), together with A141822(n) ≥ 2, which holds since the last partial
  quotient of a terminating continued fraction (k/n < 1 in lowest terms, n > 1) is at least 2.
* The partial quotients of k/n (0 < k < n) are the quotients of the Euclidean algorithm on
  (n, k): c1 = ⌊n/k⌋, then the same for (k, n mod k). This gives the standard continued
  fraction, whose last partial quotient is ≥ 2.
* Lean #eval of `zaremba` gives 2, 2, 3, 2, 5, 2, 2, 3, 3, 2, ... for n = 2, 3, ..., matching the
  data of A141822 (offset 2), and the n ≤ 200 with value 5 are 6, 54, 150 (A195901).
-/

namespace OMA.S_oeis_a141832

/-- Largest partial quotient of the continued fraction of k/n (Euclidean algorithm on (n, k));
0 when k = 0. -/
def maxPartialQuotient (n k : ℕ) : ℕ :=
  if h : k = 0 then 0 else max (n / k) (maxPartialQuotient k (n % k))
termination_by k
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

/-- A141822(n) for n > 1: the minimum of the largest partial quotient of k/n over 1 ≤ k < n
coprime to n. -/
def zaremba (n : ℕ) : ℕ :=
  (((List.range n).filter (fun k => 0 < k ∧ Nat.Coprime k n)).map (maxPartialQuotient n)).min?.getD 0

theorem main : ∀ n : ℕ, 1 < n →
    zaremba n = 2 ∨ zaremba n = 3 ∨ zaremba n = 4 ∨ zaremba n = 5 := by
  sorry

end OMA.S_oeis_a141832
