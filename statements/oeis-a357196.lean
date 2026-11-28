import Mathlib

/-!
# A357196: Number of regions in a hexagon when n internal hexagons are drawn between the 6n points that divide each side into n+1 equal parts.

Source: https://oeis.org/A357196 (OEIS Foundation, CC BY-SA 4.0).
Credit: @Solfanbtc

Conjecture (OEIS): a(n) = 6*n^2 + 1 for hexagons that only contain simple intersections when cut
by n internal hexagons. (The entry lists the n with non-simple intersections as 9, 11, 14, 19,
23, ....)

Formalization notes.
* The hexagon is the regular hexagon with vertices v_j = (cos(πj/3), sin(πj/3)), j = 0..5.
  On side j (from v_j to v_{j+1}) the division points are d(j, k) = v_j + (k/(n+1))(v_{j+1} - v_j),
  k = 1..n. Internal hexagon k is the closed polygon d(0, k), d(1, k), ..., d(5, k), so its edges
  are the segments from d(j, k) to d(j+1, k). This reading of the construction reproduces all
  17 listed terms and the entry's first non-simple values n = 9, 11, 14 (python, exact rational
  arithmetic on an affine image of the hexagon; region counts and incidences are affine
  invariant).
* Regions are the connected components of the interior of the hexagon minus the union of the
  internal edges.
* "Only simple intersections": no point other than the division points lies on three or more
  internal edges.
* Python: for every n ≤ 16 with only simple intersections the count is 6n^2 + 1.
-/

namespace OMA.S_oeis_a357196

open Real

/-- Vertex j of the regular hexagon (j taken mod 6 through the angle). -/
noncomputable def v (j : ℕ) : ℝ × ℝ := (cos (π * j / 3), sin (π * j / 3))

/-- Division point k of side j (from v j to v (j+1)) into n+1 equal parts. -/
noncomputable def d (n j k : ℕ) : ℝ × ℝ := v j + ((k : ℝ) / (n + 1)) • (v (j + 1) - v j)

/-- Edge j of internal hexagon k. -/
noncomputable def edge (n k j : ℕ) : Set (ℝ × ℝ) := segment ℝ (d n j k) (d n (j + 1) k)

/-- The union of the edges of the n internal hexagons. -/
noncomputable def drawing (n : ℕ) : Set (ℝ × ℝ) :=
  ⋃ (k ∈ Finset.Icc 1 n) (j ∈ Finset.range 6), edge n k j

/-- The division points. -/
noncomputable def divPoints (n : ℕ) : Set (ℝ × ℝ) :=
  {x | ∃ k ∈ Finset.Icc 1 n, ∃ j ∈ Finset.range 6, x = d n j k}

/-- Only simple intersections: away from the division points, no point lies on three or more
internal edges. -/
def OnlySimple (n : ℕ) : Prop :=
  ∀ x : ℝ × ℝ, x ∉ divPoints n →
    {q : ℕ × ℕ | q.1 ∈ Finset.Icc 1 n ∧ q.2 ∈ Finset.range 6 ∧ x ∈ edge n q.1 q.2}.ncard ≤ 2

/-- The open hexagon. -/
noncomputable def hexInterior : Set (ℝ × ℝ) :=
  interior (convexHull ℝ (Set.range fun j : Fin 6 => v j))

/-- A357196(n): the number of regions. -/
noncomputable def a (n : ℕ) : ℕ := Nat.card (ConnectedComponents ↥(hexInterior \ drawing n))

theorem main : ∀ n : ℕ, OnlySimple n → a n = 6 * n ^ 2 + 1 := by
  sorry

end OMA.S_oeis_a357196
