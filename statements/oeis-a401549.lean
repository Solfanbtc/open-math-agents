import Mathlib

/-!
# A401549: Order of the symmetry group of the arrangement of n points on the 2-sphere that minimizes the covering radius, i.e., the maximum spherical distance of any point of the sphere from the nearest of the n points (covering of the sphere by n equal caps of minimal radius).

Source: https://oeis.org/A401549
Credit: @Solfanbtc

Claim (entry comment, Hugo Pfoertner, 2026): the sequence continues for n = 16..20 with
24, 4, 6, 2, 8. (The listed terms are proved optimal only for n = 4, 5, 6, 7, 8, 10, 12, 14; the
desk claim is the continuation, stated here.)

Conventions.
* Points lie on the unit sphere S² ⊂ ℝ³ (`EuclideanSpace ℝ (Fin 3)`). The covering radius of a
  finite set P is sup over x ∈ S² of the distance from x to the nearest point of P. Spherical
  distance is an increasing function (2·arcsin(d/2)) of chordal distance d on the unit sphere, so
  using Euclidean distance gives the same optimal configurations.
* An arrangement of n points is optimal when its covering radius equals the infimum over all
  n-point subsets of S².
* The symmetry group counts all isometries (rotations and reflections) mapping the set onto
  itself: for a point set on the unit sphere these are the orthogonal maps of ℝ³, i.e. the linear
  isometries g with g(P) = P.
* When the optimal arrangement is not unique (n = 13 has a free point), the entry takes the
  arrangement with the largest symmetry group, so a(n) is the supremum of the symmetry orders
  over all optimal arrangements.
-/

namespace OMA.S_oeis_a401549

/-- Euclidean 3-space. -/
abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere S². -/
def S2 : Set E := Metric.sphere 0 1

/-- Covering radius of a point set: largest distance from a point of S² to the nearest point of P. -/
noncomputable def coverRad (P : Finset E) : ℝ :=
  sSup ((fun x => Metric.infDist x (P : Set E)) '' S2)

/-- Arrangements of n points on S². -/
def Configs (n : ℕ) : Set (Finset E) := {P | P.card = n ∧ (P : Set E) ⊆ S2}

/-- The optimal covering radius for n points. -/
noncomputable def optRad (n : ℕ) : ℝ := sInf (coverRad '' Configs n)

/-- Optimal arrangements. -/
def Optimal (n : ℕ) (P : Finset E) : Prop := P ∈ Configs n ∧ coverRad P = optRad n

/-- Order of the symmetry group of P (isometries of ℝ³ fixing the origin and mapping P onto P). -/
noncomputable def symOrder (P : Finset E) : ℕ :=
  Nat.card {g : E ≃ₗᵢ[ℝ] E // g '' (P : Set E) = P}

/-- A401549(n): largest symmetry order of an optimal n-point covering arrangement. -/
noncomputable def a (n : ℕ) : ℕ := sSup (symOrder '' {P | Optimal n P})

theorem main : a 16 = 24 ∧ a 17 = 4 ∧ a 18 = 6 ∧ a 19 = 2 ∧ a 20 = 8 := by
  sorry

end OMA.S_oeis_a401549
