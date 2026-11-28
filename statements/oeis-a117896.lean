import Mathlib

/-!
# A117896: Number of perfect powers between consecutive squares n^2 and (n+1)^2.

Source: https://oeis.org/A117896
Credit: @Solfanbtc

`a(n)` (offset 1) is the number of perfect powers `m = b^e` (`e ≥ 2`) with
`n^2 < m < (n+1)^2`; e.g. `a(5) = 2` (27 and 32).

Conjecture (C. L. Stewart, On heights of multiplicatively dependent algebraic numbers,
Acta Arith. 133 (2008), 97-108, as reported in the entry by C. R. Greathouse IV): `a(n) < 3` for
all but finitely many `n`. (The entry also asks whether `a(n)` is bounded at all; known upper
bounds grow with `n`.)
-/

namespace OMA.S_oeis_a117896

/-- `m` is a perfect power `b^e` with `e ≥ 2`. -/
def IsPerfectPower (m : ℕ) : Prop := ∃ b e : ℕ, 2 ≤ e ∧ b ^ e = m

open Classical in
/-- `a(n)`: the number of perfect powers strictly between `n^2` and `(n+1)^2`. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter IsPerfectPower).card

/-- Stewart's conjecture: `a(n) < 3` for all but finitely many `n`. -/
theorem main : {n : ℕ | 3 ≤ a n}.Finite := by
  sorry

end OMA.S_oeis_a117896
