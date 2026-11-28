import Mathlib

/-!
# A179786: Values y for records of the minima of the positive distance d between the seventh power of a positive integer x and the square of an integer y such that d = x^7 - y^2 (x <> k^2 and y <> k^7).

Source: https://oeis.org/A179786
Credit: @Solfanbtc

Claim (entry comment, Artur Jasinski): for any positive x ≥ A179785(n), the distance d between x^7
and the square of any y (with x not a square) cannot be less than A179784(n).

Formalization. d = x^7 - y² is a positive distance, so y² < x^7. The condition "y ≠ k^7" is
automatic when x is not a square, since then x^7 is not a square. The record values D = A179784
and X = A179785 are the listed data: all 27 listed terms of A179784, paired with the first 27
listed terms of A179785. The statement: for every listed index i, every non-square x ≥ X_i and
every y with y² < x^7 satisfy x^7 - y² ≥ D_i. This is the claim for all n with listed data (the
records are only known computationally). A python check confirms that D_i is attained at X_i
(e.g. 2^7 - 11² = 7) and that no non-square x ≤ 3·10^5 beyond X_i gives a smaller distance.
-/

namespace OMA.S_oeis_a179786

/-- Listed terms of A179784 (record distances). -/
def D : List ℕ :=
  [7, 71, 95, 448, 1756, 2215, 3983, 6271, 15231, 26775, 26870, 57475, 102703, 221916, 257963,
    9053750, 9297464, 9321703, 27188154, 48787589, 62396287, 83146412, 152244535, 44475611670,
    74378479183, 179884971502, 929051699593]

/-- The first 27 listed terms of A179785 (record positions x). -/
def X : List ℕ :=
  [2, 3, 6, 8, 10, 14, 18, 20, 28, 30, 39, 55, 59, 88, 239, 255, 257, 374, 387, 477, 1136, 1221,
    9104, 10959, 35962, 43783, 96569]

theorem main : ∀ i : ℕ, i < 27 → ∀ x y : ℕ, X.getD i 0 ≤ x → ¬ IsSquare x → y ^ 2 < x ^ 7 →
    D.getD i 0 ≤ x ^ 7 - y ^ 2 := by
  sorry

end OMA.S_oeis_a179786
