import Mathlib

/-!
# A267879: Binary representation of the middle column of the "Rule 233" elementary cellular automaton starting with a single ON (black) cell.

Source: https://oeis.org/A267879
Credit: @Solfanbtc

Claims (entry formulas), stated together:
* Colin Barker (2016, 2019): a(n) = 11·a(n-1) - 10·a(n-2) for n > 4, and
  G.f. (1 - x + x^2 - x^3 + x^4) / ((1 - x)(1 - 10x));
* Stefano Spezia (2021): a(n) = (9091·10^(n-3) - 1)/9 for n > 2.

Conventions (Wolfram numbering, as in the merged statements of this family, e.g. A266249): the
automaton runs on ℤ from one ON cell at position 0 on an all-OFF background, and the rule is applied
to every cell (including the background) at each step; the new state of a cell is bit 4l + 2c + r
of 233, where l, c, r are the old states of its left neighbour, itself and its right neighbour.
The middle column is the sequence of states of cell 0 at times 0, 1, 2, ...; a(n) is the number
whose decimal digits are the first n+1 of these bits, the state at time 0 being the leading digit:
a(n) = Σ_{t=0..n} state(t, 0)·10^(n-t). The closed form is stated in ℚ, the recurrence in ℤ, and
the g.f. as A(x) = N(x)·D(x)⁻¹ in ℚ[[x]] (D has constant term 1). A python simulation gives all 20
listed terms 1, 10, 101, 1010, 10101, 101011, ..., and the three claims for n < 60.
-/

namespace OMA.S_oeis_a267879

/-- Rule 233 as a local map: the new state of a cell from (left, centre, right). -/
def rule (l c r : Bool) : Bool := (233 : ℕ).testBit ((cond l 4 0) + (cond c 2 0) + (cond r 1 0))

/-- The configuration at time `t`, started from the single ON cell at 0. -/
def state : ℕ → ℤ → Bool
  | 0, i => decide (i = 0)
  | t + 1, i => rule (state t (i - 1)) (state t i) (state t (i + 1))

/-- A267879(n): the middle-column bits at times 0..n read as a decimal numeral. -/
def a (n : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (n + 1), (if state t 0 then 1 else 0) * 10 ^ (n - t)

open PowerSeries in
theorem main :
    (∀ n : ℕ, 4 < n → (a n : ℤ) = 11 * a (n - 1) - 10 * a (n - 2)) ∧
    PowerSeries.mk (fun n => (a n : ℚ)) =
      (1 - X + X ^ 2 - X ^ 3 + X ^ 4) * ((1 - X) * (1 - 10 * X))⁻¹ ∧
    (∀ n : ℕ, 2 < n → (a n : ℚ) = (9091 * 10 ^ (n - 3) - 1) / 9) := by
  sorry

end OMA.S_oeis_a267879
