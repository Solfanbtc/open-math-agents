import Mathlib

/-!
# A117594: Numbers whose fifth powers are closer to cubic numbers than square numbers.

Source: https://oeis.org/A117594
Credit: @Solfanbtc

`n` is a term when the distance from `n^5` to the nearest cube is positive (cubes `n` themselves
are excluded as trivial) and strictly smaller than the distance from `n^5` to the nearest square,
as in T. D. Noe's program. Equivalently: some cube `c^3` has `0 < |n^5 - c^3|` and
`|n^5 - c^3| < |n^5 - s^2|` for every `s`. E.g. `199^5` is at distance `49688` from the nearest
cube and `165882` from the nearest square.
Checked with python: this gives exactly the terms of %S, %T below `2 · 10^6`.

Conjecture (T. D. Noe, in the entry): the sequence is infinite.
-/

namespace OMA.S_oeis_a117594

/-- `n^5` is strictly closer to some (other) cube than to every square. -/
def IsTerm (n : ℕ) : Prop :=
  ∃ c : ℕ, 0 < |((n : ℤ) ^ 5 - (c : ℤ) ^ 3)| ∧
    ∀ s : ℕ, |((n : ℤ) ^ 5 - (c : ℤ) ^ 3)| < |((n : ℤ) ^ 5 - (s : ℤ) ^ 2)|

/-- There are infinitely many such `n`. -/
theorem main : {n : ℕ | IsTerm n}.Infinite := by
  sorry

end OMA.S_oeis_a117594
