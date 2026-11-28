import Mathlib

/-!
# A094926: A hexagonal spiral Fibonacci sequence.

Source: https://oeis.org/A094926
Credit: @Solfanbtc

The cells of the hexagonal grid are numbered along a clockwise spiral, as in the entry:
```
     a5  a6  a7
   a4  a0  a1  a8
     a3  a2  a9
       a11 a10
```
`a(0) = 0`, `a(1) = 1`, and `a(n) = a(n-1) + Σ a(i)` over the cells `i < n - 1` adjacent to
cell `n - 1` (`n ≥ 2`).

Coordinates. Cells are points `(x, y) ∈ ℤ²` with `x + y` even ("doubled" coordinates, `y`
pointing down); the six neighbours of a cell are at offsets `E = (2,0)`, `W = (-2,0)`,
`SE = (1,1)`, `SW = (-1,1)`, `NE = (1,-1)`, `NW = (-1,-1)`. Cell `0` is at the origin, and the
spiral is the walk whose moves are, ring after ring (`r = 1, 2, …`; ring `r` has `6r` cells):
`E`, then `SE` `r - 1` times, then `SW`, `W`, `NW`, `NE`, `E`, each `r` times.
This matches both spirals drawn in the entry's examples (2 and 3 rings), and, checked with a
python transcription of the definitions below, the recursion reproduces every term of %S, %T, %U
(`a(0..40)`).

Conjecture (Manfred Scheucher, in the entry): `a(n) ~ c · φ^n` with `φ` the golden ratio and
`c = A258639 = 0.54172002195814443386932...` (A258639 is defined as this limit), i.e.
`a(n) / φ^n` converges to a positive constant.
-/

namespace OMA.S_oeis_a094926

/-- The moves of ring `r` of the spiral, in doubled coordinates. -/
def ringMoves (r : ℕ) : List (ℤ × ℤ) :=
  [(2, 0)] ++ List.replicate (r - 1) (1, 1) ++ List.replicate r (-1, 1) ++
    List.replicate r (-2, 0) ++ List.replicate r (-1, -1) ++ List.replicate r (1, -1) ++
    List.replicate r (2, 0)

/-- Position of cell `n` of the spiral (rings `1..n` contain more than `n` moves). -/
def pos (n : ℕ) : ℤ × ℤ :=
  (((List.range (n + 1)).flatMap fun r => ringMoves (r + 1)).take n).sum

/-- Two cells of the hexagonal grid are adjacent. -/
def Adj (u v : ℤ × ℤ) : Prop :=
  v - u ∈ ({(2, 0), (-2, 0), (1, 1), (-1, 1), (1, -1), (-1, -1)} : Finset (ℤ × ℤ))

instance (u v : ℤ × ℤ) : Decidable (Adj u v) := by unfold Adj; infer_instance

/-- `vals n = [a(0), …, a(n)]`. -/
def vals : ℕ → List ℕ
  | 0 => [0]
  | 1 => [0, 1]
  | n + 2 =>
    let l := vals (n + 1)
    l ++ [l.getD (n + 1) 0 +
      ((Finset.range (n + 1)).filter fun i => Adj (pos i) (pos (n + 1))).sum
        fun i => l.getD i 0]

/-- A094926. -/
def a (n : ℕ) : ℕ := (vals n).getD n 0

/-- `a(n) / φ^n` tends to a positive constant (conjecturally `0.54172...`). -/
theorem main : ∃ c : ℝ, 0 < c ∧
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / goldenRatio ^ n) Filter.atTop (nhds c) := by
  sorry

end OMA.S_oeis_a094926
