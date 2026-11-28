import Mathlib

/-!
# A227036: Expansion of 2*(1+x^2)/((1-x)*(1-x-2*x^3)).

Source: https://oeis.org/A227036 (Roland Kneer, Jun 28 2013; OEIS Foundation, CC BY-SA 4.0).
See also K. Ryde, "Iterations of the Dragon Curve" (boundary length B(n)), and H. Verrill,
"On the Boundary of the Harter-Heighway dragon curve", arXiv:2407.17326 (2024), both linked
from the entry, which study this boundary; the claim may be proved there. It is stated
faithfully here regardless.
Credit: @Solfanbtc

Conjecture (OEIS): The perimeter of the n-th iteration of the Harter-Heighway dragon is a(n)
segments (or a(n)/2^(n/2) base units), where a(n) is the coefficient of x^n in
2*(1+x^2)/((1-x)*(1-x-2*x^3)).

Formalization notes.
* The n-th iteration of the dragon is the lattice path of 2^n unit segments starting at the
  origin heading east, turning at vertex k (1 ≤ k < 2^n) left or right according to the regular
  paperfolding sequence (A014577): writing k = 2^j (2m + 1), turn left iff m is even. Rotations
  and reflections do not change the perimeter.
* Perimeter, measured in segments: walking around the outside of the figure, every side of a
  curve segment that faces the unbounded region counts once. Exactly: the unit squares of the
  plane form a graph where two squares sharing an edge are adjacent unless that edge is a
  segment of the curve; a side of a segment counts iff the unit square on that side is in the
  unbounded connected component, i.e. reachable from the square with lower-left corner
  (2^n + 2, 0), which lies outside the box [-2^n, 2^n]^2 containing the curve. (This matches
  the entry's description 2·(number of segments) - 4·(number of enclosed squares).)
* The identity A(x) = 2(1+x^2)/((1-x)(1-x-2x^3)) for A(x) = Σ perimeter(n) x^n is stated as
  A * D = N in ℤ⟦X⟧ (D has constant term 1).
* A python implementation of exactly these definitions gives 2, 4, 8, 16, 28, 48, 84, 144,
  244, 416, 708, 1200, 2036 for n = 0..12, the listed terms.
-/

namespace OMA.S_oeis_a227036

open PowerSeries

/-- Paperfolding turn at vertex k ≥ 1: left iff the odd part 2m + 1 of k has m even. -/
def turnLeft (k : ℕ) : Bool := (k / 2 ^ k.factorization 2) / 2 % 2 == 0

/-- Heading (in quarter turns, counterclockwise from east) of segment k. -/
def heading : ℕ → ℤ
  | 0 => 0
  | k + 1 => heading k + (if turnLeft (k + 1) then 1 else -1)

/-- Unit vector for a heading. -/
def unit (h : ℤ) : ℤ × ℤ :=
  if h % 4 = 0 then (1, 0) else if h % 4 = 1 then (0, 1) else if h % 4 = 2 then (-1, 0)
  else (0, -1)

/-- Vertex k of the path. -/
def pt : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | k + 1 => pt k + unit (heading k)

/-- The unit edge traversed by segment k: (x, y, true) is the horizontal edge from (x, y) to
(x+1, y), and (x, y, false) the vertical edge from (x, y) to (x, y+1). -/
def edgeOf (k : ℕ) : ℤ × ℤ × Bool :=
  let P := pt k
  let Q := pt (k + 1)
  if P.2 = Q.2 then (min P.1 Q.1, P.2, true) else (P.1, min P.2 Q.2, false)

/-- The edges of the n-th iteration (2^n segments). -/
def edges (n : ℕ) : Finset (ℤ × ℤ × Bool) := (Finset.range (2 ^ n)).image edgeOf

/-- The two unit squares (named by their lower-left corners) on the two sides of an edge. -/
def sides (e : ℤ × ℤ × Bool) : Set (ℤ × ℤ) :=
  if e.2.2 then {(e.1, e.2.1), (e.1, e.2.1 - 1)} else {(e.1, e.2.1), (e.1 - 1, e.2.1)}

/-- Unit squares are adjacent when they share an edge that is not a segment of the curve. -/
def squareGraph (n : ℕ) : SimpleGraph (ℤ × ℤ) :=
  SimpleGraph.fromRel fun Q R =>
    (R = (Q.1 + 1, Q.2) ∧ (R.1, R.2, false) ∉ edges n) ∨
    (R = (Q.1, Q.2 + 1) ∧ (R.1, R.2, true) ∉ edges n)

/-- Perimeter of the n-th iteration, in segments. -/
noncomputable def perimeter (n : ℕ) : ℕ :=
  Set.ncard {p : (ℤ × ℤ × Bool) × (ℤ × ℤ) |
    p.1 ∈ edges n ∧ p.2 ∈ sides p.1 ∧ (squareGraph n).Reachable p.2 ((2 : ℤ) ^ n + 2, 0)}

theorem main :
    mk (fun n => (perimeter n : ℤ)) * ((1 - X) * (1 - X - 2 * X ^ 3)) =
      (2 * (1 + X ^ 2) : PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a227036
