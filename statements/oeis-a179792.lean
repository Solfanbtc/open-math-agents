import Mathlib

/-!
# A179792: Values y for records of the minima of the positive distance d between the ninth power of a positive integer x and the square of an

Source: https://oeis.org/A179792
Credit: @Solfanbtc

For a positive integer `x` that is not a square (so `x^9` is not a square), the positive distance
`d(x) = x^9 - y^2` with `y = ⌊√(x^9)⌋` is the least positive value of `x^9 - y^2`. A179790, A179791,
A179792 list the records of these minima (values `d`, `x`, `y`): in the entries' program a pair
`(x, d(x))` is kept iff `d(x) < d(x')` for every later `x'` in the search range, i.e. the records
are the suffix minima. A179790: 28, 83, 1516, 3420, ... (22 listed terms); A179791: 2, 3, 5, 6, 8, ...
(43 listed terms). (Python3: the suffix minima of `d` over `x < 4·10^5` reproduce both lists.)

Conjecture (A. Jasinski, OEIS A179790/A179791/A179792): for any positive `x ≥ A179791(n)`, the
distance `x^9 - y^2` (for `x` not a square and any `y` with `y^2 < x^9`) is not less than
A179790(n). We state it for the 22 indices `n` for which both A179790(n) and A179791(n) are listed.
(The condition "`y ≠ k^9`" in the entry only excludes the zero distance, already excluded by
`y^2 < x^9`.)
-/

namespace OMA.S_oeis_a179792

/-- The listed terms of A179790 (record distances). -/
def D : List ℕ := [28, 83, 1516, 3420, 5503, 30889, 75228, 776563, 2428283, 3035356, 29901479,
  68334642, 113284785, 776887258, 1719856432, 3353407292, 19232010711, 27678166236, 29160146546,
  305337557432, 95950163566107, 114852386371373]

/-- The first 22 listed terms of A179791 (record positions). -/
def Xs : List ℕ := [2, 3, 5, 6, 8, 13, 22, 23, 27, 62, 78, 147, 181, 203, 233, 468, 892, 1110,
  1827, 3657, 3723, 10637]

/-- Jasinski's conjecture for the 22 listed records. -/
theorem main : ∀ i : ℕ, i < 22 → ∀ x y : ℕ, Xs.getD i 0 ≤ x → ¬ IsSquare x → y ^ 2 < x ^ 9 →
    D.getD i 0 ≤ x ^ 9 - y ^ 2 := by
  sorry

end OMA.S_oeis_a179792
