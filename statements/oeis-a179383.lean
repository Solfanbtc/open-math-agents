import Mathlib

/-!
# A179383: a(n) = 2*k(n)-1 where k(n) is the sequence of positions of records in A179382.

Source: https://oeis.org/A179383
Credit: @Solfanbtc

Claims (entry comment, "some very plausible conjectures", Vladimir Shevelev, 2010), stated
together:
1. the sequence consists of primes and squares of primes. Minimal fix: a(1) = 1 is neither, so
   this is stated for n ≥ 2;
2. the set of squares in the sequence is finite;
3. a prime p ≥ 5 is in the sequence iff 2 is a primitive root modulo p (A001122);
4. there exists l such that a(n) = A139099(n + l) for all n > l.

Definitions.
* A179382(n): for d = 2n - 1, the pseudo-arithmetic progression 1, 1 <+> d, (1 <+> d) <+> d, ...
  with x <+> y = A000265(x + y) (odd part) is periodic (entry comment); A179382(n) is its smallest
  period, i.e. the minimal period of 1 under x ↦ oddpart(x + d).
* k(n) is the n-th record position of A179382 (k ≥ 1 with A179382(j) < A179382(k) for all
  1 ≤ j < k), and a(n) = 2k(n) - 1.
* A139099(n) = 2m + 1 for the n-th record position m ≥ 0 of A002326(m) = multiplicative order of
  2 modulo 2m + 1.
A python check reproduces the listed terms of A179382, A179383 and A139099, and confirms claims
1, 3 and 4 (with l = 1) for 2k - 1 < 8000; the only non-primes found are 1, 9, 25, 121, 1369.
-/

namespace OMA.S_oeis_a179383

/-- Odd part. -/
def oddPart (x : ℕ) : ℕ := x / 2 ^ padicValNat 2 x

/-- A179382(n): smallest period of the pseudo-arithmetic progression from 1 with difference 2n-1. -/
noncomputable def A179382 (n : ℕ) : ℕ :=
  Function.minimalPeriod (fun x => oddPart (x + (2 * n - 1))) 1

/-- k is a record position of A179382. -/
def IsRecord (k : ℕ) : Prop := 1 ≤ k ∧ ∀ j, 1 ≤ j → j < k → A179382 j < A179382 k

/-- A179383(n) = 2·k(n) - 1, k(n) the n-th record position (n ≥ 1). -/
noncomputable def a (n : ℕ) : ℕ := 2 * Nat.nth IsRecord (n - 1) - 1

/-- A002326(m): multiplicative order of 2 modulo 2m + 1. -/
noncomputable def A002326 (m : ℕ) : ℕ := orderOf (2 : ZMod (2 * m + 1))

/-- A139099(n) = 2m + 1 for the n-th record position m ≥ 0 of A002326. -/
noncomputable def A139099 (n : ℕ) : ℕ :=
  2 * Nat.nth (fun m => ∀ j < m, A002326 j < A002326 m) (n - 1) + 1

theorem main :
    (∀ n : ℕ, 2 ≤ n → (a n).Prime ∨ ∃ p : ℕ, p.Prime ∧ a n = p ^ 2) ∧
    {n : ℕ | 1 ≤ n ∧ IsSquare (a n)}.Finite ∧
    (∀ p : ℕ, p.Prime → 5 ≤ p → ((∃ n, 1 ≤ n ∧ a n = p) ↔ orderOf (2 : ZMod p) = p - 1)) ∧
    (∃ l : ℕ, ∀ n : ℕ, l < n → a n = A139099 (n + l)) := by
  sorry

end OMA.S_oeis_a179383
