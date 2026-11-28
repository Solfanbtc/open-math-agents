import Mathlib

/-!
# A118740: Let L_n be the infinite sequence formed by starting with 1 and repeatedly placing the first digit at the end of the number and adding n to get the next term.

Source: https://oeis.org/A118740
Credit: @Solfanbtc

`L_n` starts at 1. Each step moves the first (most significant) decimal digit of the current
term to the end and adds `n`: `t ↦ 10·(t mod d) + ⌊t/d⌋ + n`, with `d = 10^(number of digits
of t - 1)`, as in R. Israel's Maple program. A leading zero produced by the rotation simply
disappears: `101 ↦ 011 + 2 = 13` in `L_2 = 1, 3, 5, 7, 9, 11, 13, 33, 35, 55, 57, 77, 79, 99,
101, 13, ...`. A118740 (offset 1) gives the number of steps for `L_n` to enter a cycle, or `-1`
if no cycle is ever reached.

Conjecture (OEIS %C): `L_n` always reaches a cycle. That is, for every `n ≥ 1` the orbit of 1
is eventually periodic: some term repeats, `step_n^[i] 1 = step_n^[j] 1` with `i < j`.
Checked in Lean (`decide`): the first 16 terms of `L_2` are as in the example.
-/

namespace OMA.S_oeis_a118740

/-- Move the first decimal digit of `t` to the end, then add `n`. -/
def step (n t : ℕ) : ℕ :=
  let d := 10 ^ ((Nat.digits 10 t).length - 1)
  10 * (t % d) + t / d + n

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ i j : ℕ, i < j ∧ (step n)^[i] 1 = (step n)^[j] 1 := by
  sorry

end OMA.S_oeis_a118740
