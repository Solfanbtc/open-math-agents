import Mathlib

/-!
# A222068: Decimal expansion of (1/16)*Pi^2.

Source: https://oeis.org/A222068 (OEIS Foundation, CC BY-SA 4.0).
Credit: @Solfanbtc

Conjecture (OEIS comment): π^2/16 = 0.61685... is conjectured to be the density of the densest
packing of equal spheres in four dimensions (achieved for example by the D_4 lattice).

Formalization notes.
* Standard definitions (e.g. H. Cohn, "A conceptual breakthrough in sphere packing", Notices
  AMS 64 (2017)): a packing of unit balls in ℝ^4 is given by a set X of centers with pairwise
  distances at least 2 (the open unit balls are disjoint). Its upper density is
  limsup_{R → ∞} vol((⋃_{x ∈ X} B(x, 1)) ∩ B(0, R)) / vol(B(0, R)), and the sphere packing
  density Δ_4 is the supremum of the upper densities over all packings, lattice or not. The
  conjecture is Δ_4 = π^2/16. (The D_4 packing has density π^2/16, so the content is the upper
  bound; scaling makes the radius irrelevant, so unit balls lose no generality.)
* Volumes are `MeasureTheory.volume` on `EuclideanSpace ℝ (Fin 4)`, in `ℝ≥0∞`, so the limsup
  and the supremum always exist.
-/

namespace OMA.S_oeis_a222068

open MeasureTheory Metric Filter

/-- Four-dimensional Euclidean space. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- `X` is the set of centers of a packing of open unit balls. -/
def IsPacking (X : Set E4) : Prop := ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 ≤ dist x y

/-- Upper density of the union of the unit balls centered at the points of `X`. -/
noncomputable def upperDensity (X : Set E4) : ENNReal :=
  limsup (fun R : ℝ => volume ((⋃ x ∈ X, ball x 1) ∩ ball (0 : E4) R) / volume (ball (0 : E4) R))
    atTop

/-- The sphere packing density of ℝ^4. -/
noncomputable def packingDensity : ENNReal := ⨆ (X : Set E4) (_ : IsPacking X), upperDensity X

theorem main : packingDensity = ENNReal.ofReal (Real.pi ^ 2 / 16) := by
  sorry

end OMA.S_oeis_a222068
