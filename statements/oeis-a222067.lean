import Mathlib

/-!
# A222067: Decimal expansion of 1/(8*sqrt(3)).

Source: https://oeis.org/A222067
Credit: @Solfanbtc

Claim (entry comment): 1/(8√3) = 0.0721687... is the center density of the densest packing of
equal spheres in six dimensions (achieved for example by the E_6 lattice).

The center density of a packing of unit balls is its density divided by the volume of the unit
ball; in ℝ⁶ that volume is π³/6, so the claim says the optimal packing density is π³/(48√3). That
E_6 attains this is classical; the open part is that no packing is denser (the optimal density is
known only in dimensions 1, 2, 3, 8, 24).

Conventions (as in the existing packing statements of this repository):
* A packing of unit balls in ℝ⁶ is given by its set of centres X, pairwise at distance ≥ 2.
* The (upper) density of a set A is limsup_{R→∞} vol(A ∩ B(0,R)) / vol(B(0,R)); the density of a
  packing is that of the union of its balls; the optimal density is the supremum over packings.
-/

namespace OMA.S_oeis_a222067

open MeasureTheory

/-- Euclidean 6-space. -/
abbrev E := EuclideanSpace ℝ (Fin 6)

/-- `X` is the set of centres of a packing of unit balls. -/
def IsPacking (X : Set E) : Prop := ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 ≤ dist x y

/-- The upper density of a set. -/
noncomputable def upperDensity (A : Set E) : ℝ :=
  Filter.limsup (fun R : ℝ => (volume (A ∩ Metric.ball 0 R)).toReal /
    (volume (Metric.ball (0 : E) R)).toReal) Filter.atTop

/-- The optimal sphere packing density in ℝ⁶. -/
noncomputable def packingDensity : ℝ :=
  sSup {d | ∃ X : Set E, IsPacking X ∧ d = upperDensity (⋃ x ∈ X, Metric.closedBall x 1)}

/-- The optimal center density: optimal density divided by the volume of the unit ball. -/
noncomputable def centerDensity : ℝ :=
  packingDensity / (volume (Metric.ball (0 : E) 1)).toReal

theorem main : centerDensity = 1 / (8 * Real.sqrt 3) := by
  sorry

end OMA.S_oeis_a222067
