import Mathlib

/-!
# A301697: Coordination sequence for node of type V2 in "krj" 2-D tiling (or net).

Source: https://oeis.org/A301697
Credit: @Solfanbtc

The krj net (Grünbaum–Shephard, Tilings and Patterns, Table 2.2.1, 2nd row, 3rd tiling) is a
2-uniform tiling by triangles and squares with 5-valent vertices; A219529 (the 3.3.4.3.4
coordination sequence) is noted in that entry as the sequence of its V1 node.

Model (as a graph; coordination sequences depend only on the graph). Vertices are `ℤ²`, with the
edges of the square grid, and some unit cells cut by one diagonal: writing a cell by its lower-left
corner `(x, y)`, the cell has the diagonal `(x, y)–(x+1, y+1)` when `x ≡ 0 (mod 2)` and
`y ≡ 2, 3 (mod 4)`, the diagonal `(x+1, y)–(x, y+1)` when `x ≡ 1 (mod 2)` and `y ≡ 0, 1 (mod 4)`,
and no diagonal otherwise. Every vertex lies on exactly one diagonal, so it is 5-valent, with
three triangles and two squares around it. Python3 BFS: the vertices with `y` even all have
coordination sequence equal to all 64 listed terms of A301697, and those with `y` odd have A219529
(so the net is 2-uniform with these two node types, as krj). We take the V2 node `(0, 0)`.

Conjecture (R. J. Mathar, Nov 26 2018, "equivalent conjecture" to the g.f., which the entry notes
was confirmed via Shutov–Maleev): `6 a(n) = 32 n - 3 A010892(n-1) + A049347(n-1)` for `n > 0`,
where A010892 has period `[1, 1, 0, -1, -1, 0]` and A049347 period `[1, -1, 0]` (offset 0).
-/

namespace OMA.S_oeis_a301697

/-- The diagonal type of the unit cell with lower-left corner `(x, y)`:
`1` for `(x,y)–(x+1,y+1)`, `2` for `(x+1,y)–(x,y+1)`, `0` for none. -/
def diag (x y : ℤ) : ℕ :=
  if x % 2 = 0 ∧ (y % 4 = 2 ∨ y % 4 = 3) then 1
  else if x % 2 = 1 ∧ (y % 4 = 0 ∨ y % 4 = 1) then 2 else 0

/-- Neighbours in the krj net. -/
def nbrs (v : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  let x := v.1
  let y := v.2
  ({(x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)} : Finset (ℤ × ℤ)) ∪
    (if diag x y = 1 then {(x + 1, y + 1)} else ∅) ∪
    (if diag (x - 1) (y - 1) = 1 then {(x - 1, y - 1)} else ∅) ∪
    (if diag (x - 1) y = 2 then {(x - 1, y + 1)} else ∅) ∪
    (if diag x (y - 1) = 2 then {(x + 1, y - 1)} else ∅)

/-- Vertices within distance `n` of the V2 node `(0, 0)`. -/
def ball : ℕ → Finset (ℤ × ℤ)
  | 0 => {(0, 0)}
  | n + 1 => ball n ∪ (ball n).biUnion nbrs

/-- A301697(n): vertices at distance exactly `n` from a V2 node. -/
def a (n : ℕ) : ℕ := if n = 0 then 1 else (ball n).card - (ball (n - 1)).card

/-- A010892 (offset 0): period `[1, 1, 0, -1, -1, 0]`. -/
def A010892 (n : ℕ) : ℤ := [1, 1, 0, -1, -1, 0].getD (n % 6) 0

/-- A049347 (offset 0): period `[1, -1, 0]`. -/
def A049347 (n : ℕ) : ℤ := [1, -1, 0].getD (n % 3) 0

/-- Mathar's closed form for A301697. -/
theorem main : ∀ n : ℕ, 0 < n →
    6 * (a n : ℤ) = 32 * n - 3 * A010892 (n - 1) + A049347 (n - 1) := by
  sorry

end OMA.S_oeis_a301697
