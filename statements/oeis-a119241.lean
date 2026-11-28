import Mathlib

/-!
# A119241: Number of powerful numbers (A001694) between consecutive squares n^2 and (n+1)^2.

Source: https://oeis.org/A119241
Credit: @Solfanbtc

A powerful number (A001694) is an `m ≥ 1` such that `p^2 ∣ m` for every prime `p ∣ m`.
`a(n)` (offset 1) is the number of powerful `m` with `n^2 < m < (n+1)^2`; e.g. `a(5) = 2`
(27 and 32).

Conjecture (Pettigrew, entry comment): there is no upper bound on the number of powerful numbers
between consecutive squares, i.e. `a` is unbounded. This is a known result: the entry (A. Eldar)
reports that the sequence is unbounded, and that for each `k ≥ 0` the solutions of `a(x) = k`
have positive asymptotic density (P. Shiu, 1980). `main` states the unboundedness.
-/

namespace OMA.S_oeis_a119241

/-- `m` is powerful: `m ≥ 1` and `p^2 ∣ m` for every prime `p ∣ m`. -/
def IsPowerful (m : ℕ) : Prop := 1 ≤ m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ^ 2 ∣ m

open Classical in
/-- `a(n)`: the number of powerful numbers strictly between `n^2` and `(n+1)^2`. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter IsPowerful).card

/-- Pettigrew's conjecture (proved by Shiu): A119241 is unbounded. -/
theorem main : ∀ K : ℕ, ∃ n : ℕ, 1 ≤ n ∧ K ≤ a n := by
  sorry

end OMA.S_oeis_a119241
