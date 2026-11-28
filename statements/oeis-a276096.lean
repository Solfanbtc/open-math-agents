import Mathlib

/-!
# A276096: a(n) is the least number of empty convex pentagons ("convex 5-holes") spanned by a set of n points in the Euclidean plane in gener

Source: https://oeis.org/A276096
Credit: @Solfanbtc

`a(n)` (offset 1) is the least number of convex 5-holes spanned by a set of `n` points in the
Euclidean plane in general position (no three points collinear). A convex 5-hole of `S` is a
5-element subset `T ⊆ S` in convex position (no point of `T` lies in the convex hull of the
other four) whose convex hull contains no further point of `S`. (In general position a point of
`S \ T` cannot lie on the boundary of `conv T`, so "empty" can be tested on the closed hull.)
Data: 0 (n ≤ 9), 1, 2, 3, 3, 6, 9, 11 (n = 10..16).

Conjecture (M. Scheucher, Mar 22 2017, OEIS A276096): `a(n) = Θ(n^2)`. (Known:
`a(n) = Ω(n log^(4/5) n)` [Aichholzer et al., arXiv:1703.05253] and `a(n) = O(n^2)`.)
We state `a(n) =Θ(n^2)` as `n → ∞`.
-/

namespace OMA.S_oeis_a276096

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- No three distinct points of `S` are collinear. -/
def InGeneralPosition (S : Finset Plane) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r → ¬ Collinear ℝ {p, q, r}

/-- `T` is a convex 5-hole of `S`. -/
def IsConvexFiveHole (S T : Finset Plane) : Prop :=
  T ⊆ S ∧ T.card = 5 ∧
    (∀ p ∈ T, p ∉ convexHull ℝ ((T.erase p : Finset Plane) : Set Plane)) ∧
    ∀ p ∈ S \ T, p ∉ convexHull ℝ (T : Set Plane)

open scoped Classical in
/-- The number of convex 5-holes of `S`. -/
noncomputable def numFiveHoles (S : Finset Plane) : ℕ :=
  ((S.powersetCard 5).filter (fun T => IsConvexFiveHole S T)).card

/-- A276096(n): the least number of convex 5-holes of `n` points in general position. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m | ∃ S : Finset Plane, S.card = n ∧ InGeneralPosition S ∧ numFiveHoles S = m}

/-- Scheucher's conjecture: the minimum number of convex 5-holes is `Θ(n^2)`. -/
theorem main :
    Asymptotics.IsTheta Filter.atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => (n : ℝ) ^ 2) := by
  sorry

end OMA.S_oeis_a276096
