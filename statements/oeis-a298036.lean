import Mathlib

/-!
# A298036: Coordination sequence of Dual(4.6.12) tiling with respect to a 12-valent node.

Source: https://oeis.org/A298036
Credit: @Solfanbtc

Claim (entry formula): for n > 0, a(n) = 6n if n is even, and 12n if n is odd. The entry adds that
this "can easily be shown to be true" (vertices at distance 2k: 3k of valence 12 and 3k of valence
4; at distance 2k+1: 6(k+1) of valence 6 and 6(k+1) of valence 4); it is stated as given.

Model of the tiling. Dual(4.6.12), the kisrhombille tiling, is the barycentric subdivision of the
regular hexagonal tiling. Its vertices are the hexagon centres (valence 12), the hexagon vertices
(valence 6) and the edge midpoints (valence 4). Its edges join a centre to the 6 vertices and 6 edge
midpoints of its hexagon, and a hexagon vertex to the midpoints of its 3 incident edges.
Coordinates: in the basis u = (1, 0), v = (1/2, √3/2), scaled by 6, the centres are 6ℤ², the
hexagon vertices are 6ℤ² ± (2, 2), and the edge midpoints are 6ℤ² + (3, 0), (0, 3) or (-3, 3).
From a centre the 12 neighbours are at offsets (2,2), (-2,4), (-4,2), (-2,-2), (2,-4), (4,-2) (hexagon
vertices) and ±(3,0), ±(0,3), ±(-3,3) (edge midpoints). From a hexagon vertex the 3 midpoint
neighbours are at those offsets among ±(1,-2), ±(-2,1), ±(1,1) that land on a midpoint. Other points
of ℤ² are isolated and never reached. a(n) is the number of vertices at graph distance exactly n from
the centre (0, 0). A python BFS on this model confirms valences 12, 6, 4, reproduces all 20 listed
terms, and confirms the formula for 1 ≤ n < 30.
-/

namespace OMA.S_oeis_a298036

/-- Both coordinates divisible by 6. -/
def M6 (p : ℤ × ℤ) : Prop := 6 ∣ p.1 ∧ 6 ∣ p.2

/-- Hexagon centres. -/
def IsCentre (p : ℤ × ℤ) : Prop := M6 p

/-- Hexagon vertices. -/
def IsVert (p : ℤ × ℤ) : Prop := M6 (p - (2, 2)) ∨ M6 (p + (2, 2))

/-- Edge midpoints. -/
def IsMid (p : ℤ × ℤ) : Prop := M6 (p - (3, 0)) ∨ M6 (p - (0, 3)) ∨ M6 (p - (-3, 3))

/-- Offsets from a centre to its 12 neighbours. -/
def centreOffsets : Set (ℤ × ℤ) :=
  {(2, 2), (-2, 4), (-4, 2), (-2, -2), (2, -4), (4, -2), (3, 0), (0, 3), (-3, 3), (-3, 0), (0, -3), (3, -3)}

/-- Candidate offsets from a hexagon vertex to an edge midpoint. -/
def vertOffsets : Set (ℤ × ℤ) := {(1, -2), (-2, 1), (1, 1), (-1, 2), (2, -1), (-1, -1)}

/-- The edge relation before symmetrisation. -/
def R (p q : ℤ × ℤ) : Prop :=
  (IsCentre p ∧ q - p ∈ centreOffsets) ∨ (IsVert p ∧ IsMid q ∧ q - p ∈ vertOffsets)

/-- The Dual(4.6.12) (kisrhombille) tiling graph. -/
def G : SimpleGraph (ℤ × ℤ) := SimpleGraph.fromRel R

/-- A298036(n): vertices at distance n from the centre (0, 0). -/
noncomputable def a (n : ℕ) : ℕ := {q : ℤ × ℤ | G.dist (0, 0) q = n}.ncard

theorem main : ∀ n : ℕ, 0 < n → a n = if n % 2 = 0 then 6 * n else 12 * n := by
  sorry

end OMA.S_oeis_a298036
