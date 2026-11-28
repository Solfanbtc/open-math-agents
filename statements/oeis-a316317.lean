import Mathlib

/-!
# A316317: Coordination sequence for trivalent node in chamfered version of square grid.

Source: https://oeis.org/A316317
Credit: @Solfanbtc

Model of the chamfered square grid. Its tetravalent vertices are the points `O(i, j)`, `(i, j) ∈ ℤ²`,
of the square grid; inside each face `(i, j)` (with corners `O(i, j)`, `O(i+1, j)`, `O(i, j+1)`,
`O(i+1, j+1)`) sits a small square whose corner `C(i, j, dx, dy)` (`dx, dy ∈ {0, 1}`) is joined to
the grid vertex `O(i+dx, j+dy)` and to the two adjacent corners `C(i, j, 1-dx, dy)`,
`C(i, j, dx, 1-dy)` of the small square. The original grid edges are replaced by hexagons, so the
`C` vertices are trivalent and the `O` vertices tetravalent. Python3 BFS on this net gives
1, 4, 8, 8, 12, 20, 20, 20, 28, ... from an `O` vertex (A316316) and all 59 listed terms of
A316317 from a `C` vertex; `#eval` of `a` below gives the first terms.

Conjectures (OEIS A316317), stated together:
* (R. Sigrist) `a(n + 12) = a(n) + 40` for every `n > 0`;
* (R. Israel) g.f. `(1+x)^2 (1+3x^2+x^4) / ((1-x)^2 (1+x+x^2)(1+x^2))`, stated as
  `A(x) · (1-x)^2 (1+x+x^2)(1+x^2) = (1+x)^2 (1+3x^2+x^4)` in `ℤ⟦X⟧`;
* (S. Spezia) `a(n) = (30n - 9·A056594(n-1) + 6·A102283(n))/9` for `n > 0`, where A056594 has
  period `[1, 0, -1, 0]` and A102283 period `[0, 1, -1]` (offset 0); stated as
  `9 a(n) = 30n - 9·A056594(n-1) + 6·A102283(n)` in `ℤ`.
Python3 confirms all three for `n < 200`.
-/

namespace OMA.S_oeis_a316317

open PowerSeries

/-- Vertices: `inl (i, j)` is `O(i, j)`; `inr (i, j, dx, dy)` is `C(i, j, dx, dy)`. -/
abbrev V := (ℤ × ℤ) ⊕ (ℤ × ℤ × Bool × Bool)

/-- `0` or `1` as an integer. -/
def b2i (b : Bool) : ℤ := if b then 1 else 0

/-- Neighbours in the chamfered square grid. -/
def nbrs : V → Finset V
  | Sum.inl (i, j) =>
      {Sum.inr (i, j, false, false), Sum.inr (i - 1, j, true, false),
        Sum.inr (i, j - 1, false, true), Sum.inr (i - 1, j - 1, true, true)}
  | Sum.inr (i, j, dx, dy) =>
      {Sum.inl (i + b2i dx, j + b2i dy), Sum.inr (i, j, !dx, dy), Sum.inr (i, j, dx, !dy)}

/-- Vertices within distance `n` of the trivalent vertex `C(0, 0, 0, 0)`. -/
def ball : ℕ → Finset V
  | 0 => {Sum.inr (0, 0, false, false)}
  | n + 1 => ball n ∪ (ball n).biUnion nbrs

/-- A316317(n): the number of vertices at distance exactly `n`. -/
def a (n : ℕ) : ℕ := if n = 0 then 1 else (ball n).card - (ball (n - 1)).card

/-- A056594 (offset 0): period `[1, 0, -1, 0]`. -/
def A056594 (n : ℕ) : ℤ := if n % 4 = 0 then 1 else if n % 4 = 2 then -1 else 0

/-- A102283 (offset 0): period `[0, 1, -1]`. -/
def A102283 (n : ℕ) : ℤ := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

/-- Sigrist's 12-periodicity law, Israel's g.f. and Spezia's closed form for A316317. -/
theorem main :
    (∀ n : ℕ, 0 < n → a (n + 12) = a n + 40) ∧
    (PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) ^ 2 * (1 + X + X ^ 2) * (1 + X ^ 2)) =
      ((1 + X) ^ 2 * (1 + 3 * X ^ 2 + X ^ 4) : ℤ⟦X⟧)) ∧
    (∀ n : ℕ, 0 < n → 9 * (a n : ℤ) = 30 * n - 9 * A056594 (n - 1) + 6 * A102283 n) := by
  sorry

end OMA.S_oeis_a316317
