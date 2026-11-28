import Mathlib

/-!
# A245094: Total squares count in n-th generation of Pythagoras tree variation which is rhombitrihexagonal tiling.

Source: https://oeis.org/A245094
Credit: @Solfanbtc

The construction (K. Ngaokrajang, OEIS A245094): the Pythagoras tree with the base angle changed
to 60 degrees, so each square carries an equilateral triangle on its top edge and the two new
(unit) squares stand on the other two sides of that triangle. Generation 0 is one unit square;
`a(n)` counts the squares of generation `n`, excluding those overlapping a square of an earlier
generation and counting coinciding squares of the current generation once.
Data: 1, 2, 4, 8, 13, 20, 24, 27, 33, 36, 42, 45, ...

Model in `ℂ`. A square is given by an oriented base `(p, q)`; it lies to the left of `p → q`, with
vertices `p, q, q + i(q - p), p + i(q - p)`, and its top edge runs from `A = p + i(q - p)` to
`B = q + i(q - p)`. The triangle on top has apex `C = A + ω (B - A)`, `ω = e^{iπ/3}`, and the two
children are the squares with bases `(C, B)` and `(A, C)` (built outward from the triangle).
Squares are compared by their vertex sets; generation `n + 1` consists of the children of
generation `n` whose vertex set is not that of any square of generations `0..n`, and squares that
overlap an earlier generation are not grown further. Python3 (floating point) reproduces all 24
listed terms with this model (and no square of a generation arises from two different bases).

Conjectures (C. Barker, Nov 12 2014), stated together:
* `a(n) = 3((-1)^n + 6n - 5)/4` for `n > 5` (stated as `4 a(n) = 3((-1)^n + 6n - 5)` in `ℤ`);
* `a(n) = a(n-1) + a(n-2) - a(n-3)` for `n > 8`;
* g.f. `(2x^8 - 4x^7 - x^6 + 3x^5 + 3x^4 + 3x^3 + x^2 + x + 1)/((x-1)^2 (x+1))`, stated as
  `A(x) · (x-1)^2 (x+1) = numerator` in `ℚ⟦X⟧`.
(The interlacing `a(2n) = 3(3n-1)`, `a(2n+1) = 9n` is a consequence of the first.) W. Lang's
remark that the limit is the rhombitrihexagonal tiling is not a precise claim and is not stated.
Python3 confirms the three claims for `n < 80`.
-/

namespace OMA.S_oeis_a245094

open Complex PowerSeries

/-- `ω = e^{iπ/3}`. -/
noncomputable def ω : ℂ := 1 / 2 + (Real.sqrt 3 / 2 : ℝ) * I

/-- The vertex set of the square with oriented base `(p, q)`. -/
def verts (s : ℂ × ℂ) : Set ℂ := {s.1, s.2, s.2 + I * (s.2 - s.1), s.1 + I * (s.2 - s.1)}

/-- The two children of the square with base `(p, q)`. -/
noncomputable def children (s : ℂ × ℂ) : Set (ℂ × ℂ) :=
  let A := s.1 + I * (s.2 - s.1)
  let B := s.2 + I * (s.2 - s.1)
  let C := A + ω * (B - A)
  {(C, B), (A, C)}

/-- `(generation n as bases, vertex sets of all squares of generations 0..n)`. -/
noncomputable def step : ℕ → Set (ℂ × ℂ) × Set (Set ℂ)
  | 0 => ({(0, 1)}, {verts (0, 1)})
  | n + 1 =>
      let g := {c | (∃ x ∈ (step n).1, c ∈ children x) ∧ verts c ∉ (step n).2}
      (g, (step n).2 ∪ verts '' g)

/-- A245094(n): the number of distinct new squares in generation `n`. -/
noncomputable def a (n : ℕ) : ℕ := (verts '' (step n).1).ncard

/-- Barker's closed form, recurrence and g.f. for A245094. -/
theorem main :
    (∀ n : ℕ, 5 < n → 4 * (a n : ℤ) = 3 * ((-1) ^ n + 6 * n - 5)) ∧
    (∀ n : ℕ, 8 < n → (a n : ℤ) = a (n - 1) + a (n - 2) - a (n - 3)) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X + 1)) =
      (2 * X ^ 8 - 4 * X ^ 7 - X ^ 6 + 3 * X ^ 5 + 3 * X ^ 4 + 3 * X ^ 3 + X ^ 2 + X + 1 : ℚ⟦X⟧)) := by
  sorry

end OMA.S_oeis_a245094
