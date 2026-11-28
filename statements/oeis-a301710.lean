import Mathlib

/-!
# A301710: Coordination sequence for node of type V2 in "krc" 2-D tiling (or net).

Source: https://oeis.org/A301710
Credit: @Solfanbtc

The krc net (2-uniform tiling #15 of Galebach's list; Grünbaum–Shephard, Tilings and Patterns,
Table 2.2.1) has vertex types V1 = 3^6 (degree 6, A301708) and V2 = 3^3.4^2 (degree 5, A301710).

Model. The tiling consists of horizontal bands: three consecutive bands of triangles followed by
one band of squares, repeated. Vertices lie on the rows `y ∈ ℤ`; in sheared coordinates the vertex
`(y, x)` is joined to `(y, x ± 1)` (row edges), to `(y + 1, x)`, and also to `(y + 1, x - 1)` when
the band between rows `y` and `y + 1` is a triangle band, i.e. `y % 4 ≠ 3`. Row 0 lies just above
a square band, so `(0, 0)` has degree 5 and is a V2 node. (A python3 BFS on this net reproduces
all 56 listed terms of A301710 from row 0, and all 56 listed terms of A301708 from row 1; none of
the other band patterns tried matched; `#eval` of `a` below gives the first 20 terms.) `ball n` is the set of vertices at graph distance `≤ n`
from `(0, 0)`, and `a n` is the number of vertices at distance exactly `n`.

Conjecture (C. Barker, Apr 07 2018, OEIS A301710):
`a(n) = ((-i)^(1+n) + i^(1+n) + 22 n) / 4` for `n > 0`, `i = √(-1)`.
(The entry notes that the linear recurrence and g.f. were confirmed via Shutov–Maleev,
Z. Kristallogr. 235 (2020); the formula is stated here as given.)
-/

namespace OMA.S_oeis_a301710

/-- The neighbours of a vertex `(y, x)` of the krc net (sheared coordinates). -/
def nbrs (v : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  let y := v.1
  let x := v.2
  ({(y, x + 1), (y, x - 1), (y + 1, x), (y - 1, x)} : Finset (ℤ × ℤ)) ∪
    (if y % 4 ≠ 3 then {(y + 1, x - 1)} else ∅) ∪
    (if (y - 1) % 4 ≠ 3 then {(y - 1, x + 1)} else ∅)

/-- Vertices within graph distance `n` of the V2 node `(0, 0)`. -/
def ball : ℕ → Finset (ℤ × ℤ)
  | 0 => {(0, 0)}
  | n + 1 => ball n ∪ (ball n).biUnion nbrs

/-- A301710(n): the number of vertices at distance exactly `n` from a V2 node. -/
def a (n : ℕ) : ℕ := if n = 0 then 1 else (ball n).card - (ball (n - 1)).card

/-- Barker's conjectured closed form for A301710. -/
theorem main : ∀ n : ℕ, 0 < n →
    (a n : ℂ) = ((-Complex.I) ^ (1 + n) + Complex.I ^ (1 + n) + 22 * (n : ℂ)) / 4 := by
  sorry

end OMA.S_oeis_a301710
