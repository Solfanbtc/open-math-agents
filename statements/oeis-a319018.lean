import Mathlib

/-!
# A319018: Number of ON cells after n generations of two-dimensional automaton based on knight moves (see Comments for definition).

Source: https://oeis.org/A319018
Credit: @Solfanbtc

Claim (entry comments, Bradley Klee and M. F. Hasler, Dec 2018): A322050(2^k + 1) = 1, i.e. exactly
8 cells are switched on in generation 2^k + 1, and this set P_k of eight points is the set of
lattice points on the four lines y = ±2x, x = ±2y and the circle x^2 + y^2 = 5·4^k. Equivalently
(Hasler's formulation), P_k = 2^k·K, where K = {(±2, ±1), (±1, ±2)} is the set of knight moves.
The lattice points on those lines and that circle are exactly 2^k·K, so the statement
"the cells switched on in generation 2^k + 1 are exactly 2^k·K, for every k ≥ 0" contains
the whole claim (count 8 and position). The comment gives no proof, so it is stated as open.

The automaton (entry comments): cells of ℤ × ℤ, each with the 8 neighbours a knight's move away;
generation 1 has the single ON cell (0, 0); ON cells stay ON; an OFF cell is turned ON at
generation n+1 if it has exactly one ON neighbour at generation n. `on n` is the set of ON cells
after n generations (`on 0 = ∅`). A python simulation reproduces all 18 listed terms
0, 1, 9, 17, 57, ..., 1209 and the claim for 0 ≤ k ≤ 10.
-/

namespace OMA.S_oeis_a319018

/-- The eight knight moves. -/
def K : Finset (ℤ × ℤ) :=
  {(2, 1), (1, 2), (-1, 2), (-2, 1), (-2, -1), (-1, -2), (1, -2), (2, -1)}

/-- ON cells after `n` generations. -/
def on : ℕ → Finset (ℤ × ℤ)
  | 0 => ∅
  | 1 => {(0, 0)}
  | n + 2 =>
    let S := on (n + 1)
    S ∪ ((S.biUnion fun c => K.image (c + ·)).filter fun c =>
      c ∉ S ∧ (K.filter fun d => c + d ∈ S).card = 1)

/-- A319018(n): number of ON cells after n generations. -/
def a (n : ℕ) : ℕ := (on n).card

theorem main : ∀ k : ℕ,
    on (2 ^ k + 1) \ on (2 ^ k) = K.image fun v => ((2 : ℤ) ^ k * v.1, (2 : ℤ) ^ k * v.2) := by
  sorry

end OMA.S_oeis_a319018
