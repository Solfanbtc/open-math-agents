import Mathlib

/-!
# A266219: Binary representation of the middle column of the "Rule 7" elementary cellular automaton starting with a single ON (black) cell.

Source: https://oeis.org/A266219 (Robert Price, Dec 24 2015; conjectures by Colin Barker,
Dec 25 2015 and Apr 13 2019, and by Karl V. Keller, Jr., Mar 16 2022; OEIS Foundation,
CC BY-SA 4.0).
Credit: @Solfanbtc

Conjectures (OEIS):
* (Barker) a(n) = 1/198*(-9*(-1)^n+109*2^(n+1)*5^n-11).
* (Barker) a(n) = 10*a(n-1) + a(n-2) - 10*a(n-3) for n>2.
* (Barker) G.f.: (1+x-x^2) / ((1-x)*(1+x)*(1-10*x)).
* (Keller) a(n) = floor(109*10^n/99).

Formalization notes.
* Rule numbering, initial condition and evolution as in the statement of the companion entry
  A266221 (OMAStatements/S_oeis_a266221.lean): Wolfram's code, the new value of cell i is bit
  4l + 2c + r of the rule number; stage 0 has only cell 0 ON, and the rule is applied to every
  cell of ℤ (Rule 7 maps 000 to ON, so the background alternates), as
  CellularAutomaton[rule, {{1},0}, ...] in the entry's program.
* As in the program (FromDigits of the first n+1 middle cells), a(n) is the base-10 number whose
  digits are the middle cells of stages 0, 1, ..., n (stage 0 is the leading digit).
* The closed form and the floor formula have no stated range and hold at n = 0, so they are
  stated for all n; the recurrence is stated for n > 2, as in the source. Barker's closed form is
  multiplied by 198 and stated in ℤ. The g.f. identity A(x) = N/D is stated as A * D = N in
  ℤ⟦X⟧ (D has constant term 1).
* Lean #eval of `a` gives 1, 11, 110, 1101, 11010, 110101, 1101010, as in the data.
-/

namespace OMA.S_oeis_a266219

open PowerSeries

/-- Wolfram's code: the new cell is bit 4l + 2c + r of the rule number. -/
def eca (rule : ℕ) (l c r : Bool) : Bool := Nat.testBit rule (4 * l.toNat + 2 * c.toNat + r.toNat)

/-- Stage t of Rule 7 from a single ON cell at 0. -/
def state : ℕ → ℤ → Bool
  | 0, i => decide (i = 0)
  | t + 1, i => eca 7 (state t (i - 1)) (state t i) (state t (i + 1))

/-- A266219(n): the middle cells of stages 0..n read as a base-10 numeral. -/
def a (n : ℕ) : ℕ := ∑ t ∈ Finset.range (n + 1), (state t 0).toNat * 10 ^ (n - t)

theorem main :
    (∀ n : ℕ, 198 * (a n : ℤ) = -9 * (-1) ^ n + 109 * 2 ^ (n + 1) * 5 ^ n - 11) ∧
    (∀ n : ℕ, 2 < n → (a n : ℤ) = 10 * a (n - 1) + a (n - 2) - 10 * a (n - 3)) ∧
    mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 10 * X)) =
      (1 + X - X ^ 2 : PowerSeries ℤ) ∧
    (∀ n : ℕ, a n = 109 * 10 ^ n / 99) := by
  sorry

end OMA.S_oeis_a266219
