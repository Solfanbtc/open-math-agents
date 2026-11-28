import Mathlib

/-!
# A101365: In the interior of a regular n-gon with all diagonals drawn, the number of points where exactly five diagonals intersect.

Source: https://oeis.org/A101365
Credit: @Solfanbtc

Model. The regular `n`-gon has vertices `v j = exp(2πi j / n)` (`j : Fin n`) in `ℂ`; a diagonal
is the segment between two non-adjacent vertices (`v i, v j` with `i < j`, `j ≠ i + 1`, and not
`i = 0, j = n - 1`). For a point `z` of the interior of the polygon, `diagCount n z` is the number
of diagonals containing `z`. "A point where exactly `m` diagonals meet" is an interior point
`z ≠ 0` (the center is excluded, as in the entry) with `diagCount n z = m`.

Checked numerically with python (all pairwise crossings of diagonals, clustered): for `n = 18`
there are `54` points where exactly five diagonals meet (`a(18) = 54`); for `n = 30`:
`a(30) = 180`, `120 = 4n` points with exactly 6 and `30 = n` with exactly 7 diagonals, none with
more; for `n = 60`: `a(60) = 720`, none with 6, `300 = 5n` with 7, none with more.

Conjecture (Graeme McRae, checked up to `n = 210`, in the entry): for `n = 30k` (`k ≥ 1`),
* no interior point other than the center lies on more than 7 diagonals, and there are `5n`
  points (other than the center) where 6 or 7 diagonals meet;
* if `k` is odd, exactly 6 diagonals meet at `4n` points and exactly 7 at `n` points;
* if `k` is even, no point has exactly 6 diagonals, and exactly 7 meet at `5n` points.

This was proved by B. Poonen and M. Rubinstein, "The number of intersection points made by the
diagonals of a regular polygon", SIAM J. Discrete Math. 11 (1998), 135–156, whose formulas for
the number of interior points (other than the center) where exactly `k` diagonals meet give
these values (and `0` for `k ≥ 8`).
-/

namespace OMA.S_oeis_a101365

open Complex

/-- The vertices of the regular `n`-gon. -/
noncomputable def v (n : ℕ) (j : Fin n) : ℂ := exp (2 * Real.pi * I * (j : ℕ) / n)

/-- `(i, j)` (with `i < j`) is a diagonal: the vertices are not adjacent. -/
def IsDiagonal (n : ℕ) (d : Fin n × Fin n) : Prop :=
  d.1 < d.2 ∧ (d.2 : ℕ) ≠ (d.1 : ℕ) + 1 ∧ ¬ ((d.1 : ℕ) = 0 ∧ (d.2 : ℕ) = n - 1)

/-- The number of diagonals of the regular `n`-gon containing `z`. -/
noncomputable def diagCount (n : ℕ) (z : ℂ) : ℕ :=
  {d : Fin n × Fin n | IsDiagonal n d ∧ z ∈ segment ℝ (v n d.1) (v n d.2)}.ncard

/-- The interior points other than the center lying on a number of diagonals in `S`. -/
def pointsWith (n : ℕ) (S : Set ℕ) : Set ℂ :=
  {z | z ∈ interior (convexHull ℝ (Set.range (v n))) ∧ z ≠ 0 ∧ diagCount n z ∈ S}

/-- McRae's conjecture for the regular `30k`-gon (proved by Poonen and Rubinstein). -/
theorem main : ∀ k : ℕ, 1 ≤ k →
    (∀ z ∈ interior (convexHull ℝ (Set.range (v (30 * k)))), z ≠ 0 → diagCount (30 * k) z ≤ 7) ∧
    (pointsWith (30 * k) {6, 7}).ncard = 5 * (30 * k) ∧
    (Odd k → (pointsWith (30 * k) {6}).ncard = 4 * (30 * k) ∧
      (pointsWith (30 * k) {7}).ncard = 30 * k) ∧
    (Even k → (pointsWith (30 * k) {6}).ncard = 0 ∧
      (pointsWith (30 * k) {7}).ncard = 5 * (30 * k)) := by
  sorry

end OMA.S_oeis_a101365
