import Mathlib

/-!
# A109035: Number of irreducible partitions into squares. A partition is irreducible if no subpartition with 2 or more parts sums to a square

Source: https://oeis.org/A109035
Credit: @Solfanbtc

`a(n)` (offset 0) counts the partitions of `n` into (positive) squares that are irreducible: no
sub-multiset of the parts with at least 2 parts has a square sum (the whole partition counts as a
sub-multiset; the empty partition of `0` counts). Example: `a(10) = 1`, only `[9, 1]`.
Checked with python (brute force): this reproduces every term of %S, %T, %U (`a(0..101)`).

The entry notes that `a` is unbounded (David L. Harden, via sums of two squares) and that
`a(n) = 1` at every square `n`. Conjecture (in the entry): at non-square indices `a(n)` tends to
infinity, i.e. for every `M`, `a(n) ≥ M` for all large enough non-square `n`. (In the data the
last non-square `n` with `a(n) = 1` is `40`.) Whether `a` takes every positive value is asked as
an open question with no conjectured answer, and is not stated.
-/

namespace OMA.S_oeis_a109035

/-- An irreducible partition into squares. -/
def IsIrreducibleSq {n : ℕ} (p : Nat.Partition n) : Prop :=
  (∀ i ∈ p.parts, IsSquare i) ∧
    ∀ s : Multiset ℕ, s ≤ p.parts → 2 ≤ Multiset.card s → ¬ IsSquare s.sum

/-- A109035. -/
noncomputable def a (n : ℕ) : ℕ := {p : Nat.Partition n | IsIrreducibleSq p}.ncard

/-- `a(n) → ∞` along the non-square integers. -/
theorem main : ∀ M : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ¬ IsSquare n → M ≤ a n := by
  sorry

end OMA.S_oeis_a109035
