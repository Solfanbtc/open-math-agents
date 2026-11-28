import Mathlib

/-!
# A256965: Decimal expansion of sqrt(2) + sqrt(3/2).

Source: https://oeis.org/A256965
Credit: @Solfanbtc

Claim (entry comment): √2 + √(3/2) = 2.63895843... is the minimal length of a fence ensuring
privacy of a square garden: the opaque square problem for the unit square (B. Kawohl, "The opaque
square and the opaque circle", 1997; I. Stewart, Scientific American 284 (2001)).

Formalization.
* The garden is the closed unit square Q = [0,1]² in the Euclidean plane.
* A fence is a finite union of closed straight segments [a_i, b_i]; its length is Σ |a_i b_i|
  (overlapping pieces are counted with multiplicity, which cannot lower the minimum).
* The fence ensures privacy (is opaque for Q) when every straight line that meets Q meets the
  fence, i.e. no line of sight crosses the garden without hitting the fence.
* "Minimal length" is stated as `IsLeast`: some opaque fence has length √2 + √(3/2) (the known
  construction: the Steiner tree of three corners plus a segment from the fourth corner towards
  the center), and no opaque fence is shorter. The conjecture is the lower bound.
Restricting to finite unions of segments follows the "fence" of the source; the classical
problem also considers rectifiable curves.
-/

namespace OMA.S_oeis_a256965

/-- The Euclidean plane. -/
abbrev P := EuclideanSpace ℝ (Fin 2)

/-- The closed unit square. -/
def Q : Set P := {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

/-- The union of the segments of a fence. -/
def fenceSet (F : Finset (P × P)) : Set P := ⋃ s ∈ F, segment ℝ s.1 s.2

/-- Total length of a fence. -/
noncomputable def fenceLength (F : Finset (P × P)) : ℝ := ∑ s ∈ F, dist s.1 s.2

/-- Every line meeting the square meets the fence. -/
def Opaque (F : Finset (P × P)) : Prop :=
  ∀ p v : P, v ≠ 0 → (∃ t : ℝ, p + t • v ∈ Q) → ∃ t : ℝ, p + t • v ∈ fenceSet F

theorem main :
    IsLeast {L : ℝ | ∃ F : Finset (P × P), Opaque F ∧ fenceLength F = L}
      (Real.sqrt 2 + Real.sqrt (3 / 2)) := by
  sorry

end OMA.S_oeis_a256965
