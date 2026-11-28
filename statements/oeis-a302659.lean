import Mathlib

/-!
# A302659: Lexicographically earliest sequence of distinct positive terms such that, for any n > 0, A065368(a(n) * a(n+1)) = 0.

Source: https://oeis.org/A302659 (Rémy Sigrist, Apr 11 2018; OEIS Foundation, CC BY-SA 4.0).
Credit: @Solfanbtc

Comments (OEIS): for any base b > 1, let s_b be the alternate sum of digits in base b
(s_3 = A065368); build an analog f_b of this sequence by considering s_b instead of A065368. f_b
is well defined: for any k > 0, s_b(k * (1 + b^(2*i + 1))) = 0 whenever k < b^(2*i + 1), hence we
can always extend the sequence.

Conjecture (OEIS): f_b is a permutation of the natural numbers (for every base b > 1; A302659 is
f_3).

Formalization notes.
* s_b(m) = Σ_i (-1)^i d_i, where d_0, d_1, ... are the base-b digits of m from the least
  significant one (A065368: "replace 3^k with (-1)^k in the ternary expansion").
* Since the sequence can always be extended (comment above), the lexicographically earliest
  sequence of distinct positive terms with s_b(a(n) a(n+1)) = 0 for all n ≥ 1 is the greedy one:
  a(1) = 1 and a(n+1) is the least positive integer, not among a(1), ..., a(n), with
  s_b(a(n) a(n+1)) = 0. It is given by its specification `IsF b`, which determines it uniquely
  (each term is a least element), and such a sequence exists by the extension argument. Indices
  are the OEIS ones (offset 1); `a 0` is unused.
* "Permutation of the natural numbers": the terms are distinct positive integers, so the claim
  is that n ↦ a(n), n ≥ 1, is a bijection onto the positive integers.
* Python: the greedy rule reproduces the 66 listed terms of A302659 (b = 3), and for b = 2, 3,
  10 the first 3000 terms contain every integer below 2251, 2215 and 1648 respectively.
-/

namespace OMA.S_oeis_a302659

/-- Alternating sum of base-b digits, starting with + at the units digit. -/
def altDigitSum (b m : ℕ) : ℤ :=
  ((Nat.digits b m).zipIdx.map fun p => (-1 : ℤ) ^ p.2 * (p.1 : ℤ)).sum

/-- `a` is f_b: a(1) = 1 and each a(n+1) is the least new positive integer with
s_b(a(n) a(n+1)) = 0. -/
def IsF (b : ℕ) (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ ∀ n, 1 ≤ n →
    0 < a (n + 1) ∧ (∀ i, 1 ≤ i → i ≤ n → a i ≠ a (n + 1)) ∧
    altDigitSum b (a n * a (n + 1)) = 0 ∧
    ∀ k, 0 < k → k < a (n + 1) → (∀ i, 1 ≤ i → i ≤ n → a i ≠ k) →
      altDigitSum b (a n * k) ≠ 0

theorem main : ∀ b : ℕ, 1 < b → ∀ a : ℕ → ℕ, IsF b a →
    Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a302659
