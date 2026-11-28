import Mathlib

/-!
# A151323: Number of walks within N^2 (the first quadrant of Z^2) starting at (0,0) and consisting of n steps taken from {(-1, -1), (-1, 0), (0, -1), (0, 1), (1, 0), (1, 1)}.

Source: https://oeis.org/A151323 (Manuel Kauers, 2008; conjecture by R. J. Mathar,
Oct 26 2012; OEIS Foundation, CC BY-SA 4.0).
Credit: @Solfanbtc

Conjecture (OEIS): (n+1)*a(n) - 2*(2*n+1)*a(n-1) - 12*(n-1)*a(n-2) = 0.

Formalization notes.
* A walk of length n is a sequence of n steps from the six allowed steps, and it stays within
  ℕ^2 iff every partial sum (position after the first i steps, 0 ≤ i ≤ n) has both coordinates
  ≥ 0. The ending point is free.
* The recurrence involves a(n-2), so it is stated for n ≥ 2 (offset 0), over ℤ.
* Python (dynamic programming over end points) reproduces the 26 listed terms and confirms
  the recurrence for 2 ≤ n < 300. Lean #eval of `a` gives 1, 3, 14, 67, 342, 1790.
-/

namespace OMA.S_oeis_a151323

/-- The six allowed steps. -/
def steps : Fin 6 → ℤ × ℤ := ![(-1, -1), (-1, 0), (0, -1), (0, 1), (1, 0), (1, 1)]

/-- Position after the first `i` steps of the walk `w`. -/
def position {n : ℕ} (w : Fin n → Fin 6) (i : ℕ) : ℤ × ℤ :=
  ∑ j : Fin n, if j.val < i then steps (w j) else 0

/-- The walk stays in the first quadrant. -/
def StaysInQuadrant {n : ℕ} (w : Fin n → Fin 6) : Prop :=
  ∀ i ≤ n, 0 ≤ (position w i).1 ∧ 0 ≤ (position w i).2

instance {n : ℕ} (w : Fin n → Fin 6) : Decidable (StaysInQuadrant w) := by
  unfold StaysInQuadrant; infer_instance

/-- A151323(n). -/
def a (n : ℕ) : ℕ := (Finset.univ.filter (fun w : Fin n → Fin 6 => StaysInQuadrant w)).card

theorem main : ∀ n : ℕ, 2 ≤ n →
    ((n : ℤ) + 1) * a n - 2 * (2 * (n : ℤ) + 1) * a (n - 1) - 12 * ((n : ℤ) - 1) * a (n - 2) = 0 := by
  sorry

end OMA.S_oeis_a151323
