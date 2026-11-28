import Mathlib

/-!
# A109038: Number of irreducible partitions into smaller triangular numbers. A partition is irreducible if no subpartition with 2 or more parts sums to a smaller triangular number.

Source: https://oeis.org/A109038
Credit: @Solfanbtc

`a(n)` (offset 0) counts the partitions of `n` whose parts are triangular numbers `t` with
`1 ≤ t < n` ("smaller"), and which are irreducible: no sub-multiset of the parts with at least 2
parts sums to a triangular number smaller than `n`. (The empty partition of `0` counts, and
`a(1) = 0`.) Example: `a(9) = 1`, only `[6, 3]`.
Checked with python (brute force): this reproduces every term of %S, %T, %U (`a(0..94)`).
At non-triangular `n` this agrees with A109037.

Conjecture (in the entry): `lim_{n→∞} a(n) = ∞`.
-/

namespace OMA.S_oeis_a109038

open Filter

/-- Triangular numbers `k(k+1)/2`. -/
def IsTri (t : ℕ) : Prop := ∃ k : ℕ, t = k * (k + 1) / 2

/-- An irreducible partition of `n` into smaller triangular numbers. -/
def IsIrreducible {n : ℕ} (p : Nat.Partition n) : Prop :=
  (∀ i ∈ p.parts, IsTri i ∧ i < n) ∧
    ∀ s : Multiset ℕ, s ≤ p.parts → 2 ≤ Multiset.card s → ¬ (IsTri s.sum ∧ s.sum < n)

/-- A109038. -/
noncomputable def a (n : ℕ) : ℕ := {p : Nat.Partition n | IsIrreducible p}.ncard

/-- `a(n) → ∞`. -/
theorem main : Tendsto a atTop atTop := by
  sorry

end OMA.S_oeis_a109038
