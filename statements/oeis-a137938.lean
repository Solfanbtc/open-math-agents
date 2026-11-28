import Mathlib

/-!
# A137938: Number of 4-way intersections in the interior of a regular 6n-gon.

Source: https://oeis.org/A137938
Credit: @Solfanbtc

The regular `m`-gon has vertices `v_j = exp(2πij/m)`, `0 ≤ j < m`. A diagonal joins two
non-adjacent vertices. A point `P` lies on the diagonal when it is in its relative interior, the
open segment. Every such point is interior to the polygon. `cnt m P` is the number of diagonals
through `P`.

Conjecture (OEIS %C, checked there for `m ≤ 210`): for `m = 30k` (`k ≥ 1`), no interior point other
than the center lies on more than 7 diagonals, and there are `5m` points where 6 or 7 diagonals
meet. If `k` is odd, exactly 6 diagonals meet at each of `4m` points and exactly 7 at each of `m`
points. If `k` is even, no point (other than the center) has exactly 6 diagonals, and exactly 7
meet at each of `5m` points. We state the last three claims, which imply the `5m` count. Checked numerically in Python. For
`m = 30` the counts of points (center excluded) on exactly 2..7 diagonals are 13800, 2250, 420,
180, 120, 30. For `m = 60` they are 375060, 25320, 3780, 720, 0 and 300. The 4-fold counts are the
entries `a(5) = 420` and `a(10) = 3780`.

Reference: B. Poonen and M. Rubinstein, The number of intersection points made by the diagonals of
a regular polygon (SIAM J. Discrete Math. 1998; arXiv:math/9508209, corrected 2006). It gives exact
formulas for the number of points where exactly `k` diagonals meet, and the claim appears to follow
from them. We state it faithfully either way.
-/

namespace OMA.S_oeis_a137938

open Complex

/-- The vertex `v_j` of the regular `m`-gon. -/
noncomputable def v (m : ℕ) (j : Fin m) : ℂ := exp (2 * Real.pi * I * (j : ℕ) / m)

/-- The number of diagonals of the regular `m`-gon through `P` (in their relative interiors). -/
noncomputable def cnt (m : ℕ) (P : ℂ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin m × Fin m)).filter (fun ij =>
    (ij.1 : ℕ) < ij.2 ∧ (ij.2 : ℕ) - ij.1 ≠ 1 ∧ (ij.2 : ℕ) - ij.1 ≠ m - 1 ∧
      P ∈ openSegment ℝ (v m ij.1) (v m ij.2))).card

theorem main : ∀ k : ℕ, 1 ≤ k →
    (∀ P : ℂ, P ≠ 0 → cnt (30 * k) P ≤ 7) ∧
    {P : ℂ | P ≠ 0 ∧ cnt (30 * k) P = 6}.ncard = (if Odd k then 4 * (30 * k) else 0) ∧
    {P : ℂ | P ≠ 0 ∧ cnt (30 * k) P = 7}.ncard = (if Odd k then 30 * k else 5 * (30 * k)) := by
  sorry

end OMA.S_oeis_a137938
