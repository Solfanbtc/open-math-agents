import Mathlib

/-!
# A222071: Decimal expansion of (1/105)*Pi^3.

Source: https://oeis.org/A222071
Credit: @Solfanbtc

Claim (entry comment): π³/105 = 0.29529... is the density of the densest packing of equal spheres
in 7 dimensions (achieved for example by the E_7 lattice). Stated as: the optimal sphere packing
density in ℝ⁷ equals π³/105. (That the E_7 packing has density π³/105 is classical; the open part
is that no packing is denser. The optimal density is known only in dimensions 1, 2, 3, 8, 24.)

Conventions (as in the existing packing statements of this repository):
* A packing of unit balls in ℝ⁷ is given by its set of centres X, with pairwise distances ≥ 2
  (closed unit balls with disjoint interiors).
* The (upper) density of a set A is limsup_{R→∞} vol(A ∩ B(0,R)) / vol(B(0,R)); the density of
  the packing is the density of the union of its balls.
* The optimal packing density is the supremum of these densities over all packings.
-/

namespace OMA.S_oeis_a222071

open MeasureTheory

/-- Euclidean 7-space. -/
abbrev E := EuclideanSpace ℝ (Fin 7)

/-- `X` is the set of centres of a packing of unit balls. -/
def IsPacking (X : Set E) : Prop := ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 ≤ dist x y

/-- The upper density of a set. -/
noncomputable def upperDensity (A : Set E) : ℝ :=
  Filter.limsup (fun R : ℝ => (volume (A ∩ Metric.ball 0 R)).toReal /
    (volume (Metric.ball (0 : E) R)).toReal) Filter.atTop

/-- The optimal sphere packing density in ℝ⁷. -/
noncomputable def packingDensity : ℝ :=
  sSup {d | ∃ X : Set E, IsPacking X ∧ d = upperDensity (⋃ x ∈ X, Metric.closedBall x 1)}

theorem main : packingDensity = Real.pi ^ 3 / 105 := by
  sorry

end OMA.S_oeis_a222071
