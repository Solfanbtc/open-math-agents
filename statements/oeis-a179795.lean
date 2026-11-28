import Mathlib

/-!
# A179795: Values y for records of the minima of the positive distance d between the eleventh power of a positive integer x and the square of an integer y such that d = x^11 - y^2 (x <> k^2 and y <> k^11).

Source: https://oeis.org/A179795
Credit: @Solfanbtc

Claim (entry comment, Artur Jasinski): for any positive x ≥ A179794(n), the distance d between x^11
and the square of any y (with x not a square) cannot be less than A179793(n).

Formalization (as for the companion entry A179786). d = x^11 - y² is a positive distance, so
y² < x^11. The condition "y ≠ k^11" is automatic when x is not a square. The record values
D = A179793 and X = A179794 are the listed data: all 22 listed terms of A179793, paired with the
first 22 listed terms of A179794. The statement: for every listed index i, every non-square
x ≥ X_i and every y with y² < x^11 satisfy x^11 - y² ≥ D_i. A python check confirms that D_i is
attained at X_i (e.g. 2^11 - 45² = 23) and that no non-square x ≤ 2·10^5 beyond X_i gives a
smaller distance.
-/

namespace OMA.S_oeis_a179795

/-- Listed terms of A179793 (record distances). -/
def D : List ℕ :=
  [23, 747, 8847, 12654, 166831, 484471, 573055, 1248668, 1602775, 8764352, 72820023, 94338007,
    143404871, 155195023, 262310000, 1529935249, 4884962400, 19571071932, 146228748359,
    318603821009, 635586109888, 1305633968055]

/-- The first 22 listed terms of A179794 (record positions x). -/
def X : List ℕ :=
  [2, 3, 6, 7, 8, 10, 14, 18, 20, 26, 28, 32, 38, 52, 60, 77, 145, 168, 222, 237, 268, 279]

theorem main : ∀ i : ℕ, i < 22 → ∀ x y : ℕ, X.getD i 0 ≤ x → ¬ IsSquare x → y ^ 2 < x ^ 11 →
    D.getD i 0 ≤ x ^ 11 - y ^ 2 := by
  sorry

end OMA.S_oeis_a179795
