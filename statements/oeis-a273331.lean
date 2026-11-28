import Mathlib

/-!
# A273331: Number of active (ON, black) cells at stage 2^n-1 of the two-dimensional cellular automaton defined by "Rule 654", based on the 5-celled von Neumann neighborhood.

Source: https://oeis.org/A273331
Credit: @Solfanbtc

Claim (entry formula, conjectured by Lars Blomberg, 2016): a(n) = (53·4^(n-2) - 5)/3 for n > 2.

Conventions (as in the merged statements of this family, e.g. A273443):
* Rule numbering: Wolfram's outer totalistic code for the 5-cell von Neumann neighbourhood, as in
  the entry's program (CAStep with kernel {{0,2,0},{2,1,2},{0,2,0}}): the new state of a cell is
  bit c + 2s of 654, where c is its own state and s the number of ON cells among its four
  orthogonal neighbours.
* Stage 0 has only the origin ON on ℤ²; each stage applies the rule to every cell (bit 0 of 654 is
  0, so the background stays OFF).
* As in the entry's program, stage t is counted in the square -t..t × -t..t (the pattern grows by
  at most one cell per stage, so nothing is lost), and a(n) is the count at stage 2^n - 1.
* The closed form is stated in ℚ. A python simulation gives the 11 listed terms
  1, 5, 17, 69, ..., 1157801 for n ≤ 10, and the claim for 3 ≤ n ≤ 10.
-/

namespace OMA.S_oeis_a273331

/-- Stage t of the two-dimensional Rule 654 from a single ON cell at the origin. -/
def state : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | t + 1, x, y => Nat.testBit 654 ((state t x y).toNat + 2 * ((state t (x - 1) y).toNat +
      (state t (x + 1) y).toNat + (state t x (y - 1)).toNat + (state t x (y + 1)).toNat))

/-- Number of ON cells of stage t in the square -t..t × -t..t. -/
def on (t : ℕ) : ℕ :=
  ((Finset.range (2 * t + 1) ×ˢ Finset.range (2 * t + 1)).filter fun p : ℕ × ℕ =>
    state t ((p.1 : ℤ) - t) ((p.2 : ℤ) - t)).card

/-- A273331(n) = ON cells at stage 2^n - 1. -/
def a (n : ℕ) : ℕ := on (2 ^ n - 1)

theorem main : ∀ n : ℕ, 2 < n → (a n : ℚ) = (53 * 4 ^ (n - 2) - 5) / 3 := by
  sorry

end OMA.S_oeis_a273331
