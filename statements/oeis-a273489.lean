import Mathlib

/-!
# A273489: Number of active (ON, black) cells at stage 2^n-1 of the two-dimensional cellular automaton defined by "Rule 758", based on the 5-celled von Neumann neighborhood.

Source: https://oeis.org/A273489
Credit: @Solfanbtc

Claims (entry formulas), stated together:
* a(n) = 2·4^n - 4·3^(n-1) + 2·2^n - 23 for n > 2;
* (Colin Barker, 2016) a(n) = 10a(n-1) - 35a(n-2) + 50a(n-3) - 24a(n-4) for n > 6;
* (Colin Barker, 2016) G.f. (1 - 5x + 6x^2 + 72x^4 - 320x^5 + 384x^6) / ((1-x)(1-2x)(1-3x)(1-4x)).

Conventions (as in the merged statements of this family, e.g. A273443):
* Rule numbering: Wolfram's outer totalistic code for the 5-cell von Neumann neighbourhood (the
  entry's CAStep with kernel {{0,2,0},{2,1,2},{0,2,0}}): the new state of a cell is bit c + 2s of
  758, where c is its own state and s the number of ON cells among its four orthogonal neighbours.
* Stage 0 has only the origin ON on ℤ²; each stage applies the rule to every cell (bit 0 of 758 is
  0, so the background stays OFF). Stage t is counted in the square -t..t × -t..t, and a(n) is the
  count at stage 2^n - 1.
* The closed form and the recurrence are stated in ℤ. The g.f. identity A(x) = N/D is stated as
  A·D = N in ℤ[[x]] (D has constant term 1).
A python simulation gives the 11 listed terms 1, 5, 21, 85, ..., 2020445 for n ≤ 10, and all
three claims on that range.
-/

namespace OMA.S_oeis_a273489

open PowerSeries

/-- Stage t of the two-dimensional Rule 758 from a single ON cell at the origin. -/
def state : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | t + 1, x, y => Nat.testBit 758 ((state t x y).toNat + 2 * ((state t (x - 1) y).toNat +
      (state t (x + 1) y).toNat + (state t x (y - 1)).toNat + (state t x (y + 1)).toNat))

/-- Number of ON cells of stage t in the square -t..t × -t..t. -/
def on (t : ℕ) : ℕ :=
  ((Finset.range (2 * t + 1) ×ˢ Finset.range (2 * t + 1)).filter fun p : ℕ × ℕ =>
    state t ((p.1 : ℤ) - t) ((p.2 : ℤ) - t)).card

/-- A273489(n) = ON cells at stage 2^n - 1. -/
def a (n : ℕ) : ℕ := on (2 ^ n - 1)

theorem main :
    (∀ n : ℕ, 2 < n → (a n : ℤ) = 2 * 4 ^ n - 4 * 3 ^ (n - 1) + 2 * 2 ^ n - 23) ∧
    (∀ n : ℕ, 6 < n →
      (a n : ℤ) = 10 * a (n - 1) - 35 * a (n - 2) + 50 * a (n - 3) - 24 * a (n - 4)) ∧
    mk (fun n => (a n : ℤ)) * ((1 - X) * (1 - 2 * X) * (1 - 3 * X) * (1 - 4 * X)) =
      (1 - 5 * X + 6 * X ^ 2 + 72 * X ^ 4 - 320 * X ^ 5 + 384 * X ^ 6 : PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a273489
