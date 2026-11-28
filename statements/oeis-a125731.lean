import Mathlib

/-!
# A125731: a(n) = minimal number of steps to get from 1 to n, where a step is x -> 3x+1 if x is odd, or x -> either x/2 or 3x+1 if x is even.

Source: https://oeis.org/A125731
Credit: @Solfanbtc

A step is `x → 3x + 1` (any `x`), or `x → x/2` if `x` is even. `a(n)` (offset 1) is the least
number of steps from 1 to `n`, or `-1` if `n` cannot be reached: 0, 2, -1, 1, 6, -1, ...
(python3 breadth-first search, with intermediate values up to `10^7`, reproduces the 70 listed
terms). A step never produces a multiple of 3 from a non-multiple of 3 (`3x + 1 ≡ 1` and halving
keeps divisibility by 3 unchanged), so `a(3k) = -1`.

Conjecture (D. Applegate and N. J. A. Sloane, in the entry): `a(n) ≥ 0` for every `n` that is not
a multiple of 3, i.e. every such `n ≥ 1` can be reached from 1. python3: true for all
`n ≤ 20000`.
-/

namespace OMA.S_oeis_a125731

/-- One step: `x → 3x + 1`, or `x → x / 2` for even `x`. -/
def Step (x y : ℕ) : Prop := y = 3 * x + 1 ∨ (Even x ∧ y = x / 2)

/-- Conjecture: every positive integer not divisible by 3 is reachable from 1. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ¬ 3 ∣ n → Relation.ReflTransGen Step 1 n := by
  sorry

end OMA.S_oeis_a125731
