import Mathlib

/-!
# A109912: Beginning with 1, least multiple of a(n) not divisible by 5 such that no digit is common between a(n) and a(n+1).

Source: https://oeis.org/A109912
Credit: @Solfanbtc

`a(0) = 1`, and `a(n+1)` is the least positive multiple `m` of `a(n)` with `5 ∤ m` such that
`m` and `a(n)` have no decimal digit in common. If there is no such `m`, the sequence stops;
below `next` is then `0` (`sInf ∅ = 0`), and stays `0`.
Checked with python (brute force): this reproduces `a(0..13)`; the listed `a(12..15)` have digit
sets exactly `{4,5,6,9}, {0,1,2,3,7,8}, {4,5,6,9}, {0,1,2,3,7,8}`.

Conjecture (William Rex Marshall, 2005, in the entry): the sequence is infinite, with the terms
from `a(12)` on alternating between integers with the four digits `4, 5, 6, 9` and integers with
the remaining six digits `0, 1, 2, 3, 7, 8`. Stated: every `a(n)` exists (`a n ≠ 0`), and for
`n ≥ 12` the digits of `a(n)` lie in `{4,5,6,9}` for even `n` and in `{0,1,2,3,7,8}` for odd `n`.
(The entry's first comment, by the author, rather guesses the sequence is finite.)
-/

namespace OMA.S_oeis_a109912

/-- The least positive multiple of `x`, not divisible by `5`, sharing no digit with `x`. -/
noncomputable def next (x : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ x ∣ m ∧ ¬ 5 ∣ m ∧ ∀ d ∈ Nat.digits 10 m, d ∉ Nat.digits 10 x}

/-- A109912 (offset 0). -/
noncomputable def a : ℕ → ℕ
  | 0 => 1
  | n + 1 => next (a n)

/-- The sequence never stops, and from `a(12)` on its digits alternate between `{4,5,6,9}`
and `{0,1,2,3,7,8}`. -/
theorem main : (∀ n : ℕ, a n ≠ 0) ∧
    ∀ n : ℕ, 12 ≤ n → ∀ d ∈ Nat.digits 10 (a n),
      d ∈ (if Even n then ({4, 5, 6, 9} : Finset ℕ) else {0, 1, 2, 3, 7, 8}) := by
  sorry

end OMA.S_oeis_a109912
