import Mathlib

/-!
# A124689: Position of the first n in the decimal expansion of e^n, or -1 if the digits of n never appear.

Source: https://oeis.org/A124689
Credit: @Solfanbtc

The decimal expansion of `e^n` is read as one digit string, integer-part digits first and the
decimal point ignored (e.g. `e^2 = 7.3890560989...` gives `7, 3, 8, 9, 0, ...`). `a(n)`
(offset 0) is the position of the first occurrence of the decimal digits of `n` as a contiguous
block, or `-1` if they never appear. `a(0) = -1`, since `e^0 = 1` has no digit 0.

Conjecture (C. Hilliard, OEIS %C): `-1` only occurs at the first entry. That is, for every
`n ≥ 1` the digits of `n` occur somewhere in the decimal expansion of `e^n`. The data were
computed with 1000-digit precision.

Encoding: for `x ≥ 1` whose integer part has `L` digits, digit `j ≥ 0` of the string is
`⌊x · 10^(j + 1 - L)⌋ mod 10` (`j = 0` is the leading digit). `e^n > 1` for `n ≥ 1`.
-/

namespace OMA.S_oeis_a124689

/-- The `j`-th digit (0-indexed, leading digit first) of the decimal string of `x ≥ 1`. -/
noncomputable def digitAt (x : ℝ) (j : ℕ) : ℕ :=
  let L : ℤ := (Nat.digits 10 ⌊x⌋₊).length
  (⌊x * (10 : ℝ) ^ ((j : ℤ) + 1 - L)⌋₊) % 10

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ j : ℕ, ∀ i < (Nat.digits 10 n).length,
    digitAt (Real.exp n) (j + i) = (Nat.digits 10 n).reverse.getD i 0 := by
  sorry

end OMA.S_oeis_a124689
