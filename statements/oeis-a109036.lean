import Mathlib

/-!
# A109036: Number of irreducible partitions into smaller squares. A partition is irreducible if no subpartition with 2 or more parts sums to a square smaller than n.

Source: https://oeis.org/A109036
Credit: @Solfanbtc

`a(n)` (offset 0) counts the partitions of `n` into squares smaller than `n` such that no
sub-multiset with at least 2 parts sums to a square smaller than `n`. E.g. `a(10) = 1` for
`[9, 1]`, while `[4, 4, 1, 1]`, `[4, 1^6]`, `[1^10]` contain `[4, 4, 1]` or `[1^4]`, summing to a
square. `a(0) = 1` (the empty partition) and `a(1) = 0` (no square in `[1, 1)`). The parts are
positive squares, `0` not being a part. The definition below was evaluated in Lean for
`n ≤ 12`, and the same definition in Python for `n < 30`; both match the data.

Conjecture (F. T. Adams-Watters, OEIS %C): `lim_{n → ∞} a(n) = ∞`.
-/

namespace OMA.S_oeis_a109036

/-- An irreducible partition of `n` into smaller squares. -/
def Good (n : ℕ) (p : Nat.Partition n) : Prop :=
  (∀ x ∈ p.parts, IsSquare x ∧ x < n) ∧
    ∀ s ∈ p.parts.powerset, 2 ≤ Multiset.card s → ¬ (IsSquare s.sum ∧ s.sum < n)

instance (n : ℕ) : DecidablePred (Good n) := fun p => by unfold Good; infer_instance

/-- A109036(n). -/
def a (n : ℕ) : ℕ := (Finset.univ.filter (Good n)).card

theorem main : Filter.Tendsto a Filter.atTop Filter.atTop := by
  sorry

end OMA.S_oeis_a109036
