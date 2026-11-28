import Mathlib

/-!
# A266838: Binary representation of the n-th iteration of the "Rule 67" elementary cellular automaton starting with a single ON (black) cell.

Source: https://oeis.org/A266838
Credit: @Solfanbtc

Model. The elementary cellular automaton with Wolfram code 67 runs on `ℤ`: the new state of cell
`i` is bit `4 l + 2 c + r` of 67, where `l, c, r` are the old states of cells `i-1, i, i+1`.
At stage 0 only cell 0 is ON. The rule is applied to every cell, so the background alternates
(`000 ↦ 1`, `111 ↦ 0`). `a(n)` is the row of stage `n` restricted to cells `-n..n`, written as a
string of binary digits and read as a decimal number (cell `n` is the last digit), as in Wolfram's
convention used by the entry: 1, 100, 1010, 1100001, 1011100, 11100001011, ...

Conjectures (OEIS A266838), stated together:
* (C. Barker) `a(n) = 11001 a(n-2) - 10011000 a(n-4) + 10000000 a(n-6)` for `n > 9`;
* (C. Barker) g.f. `(1 + 100x - 9991x^2 - 99x^3 - 88910x^4 - 9990x^5 - 10901100x^6 - 99900x^7
  + 11000000x^8 - 1000000x^9) / ((1-x)(1+x)(1-100x)(1+100x)(1-1000x^2))`, stated as
  `A(x) · denominator = numerator` in `ℚ⟦X⟧`;
* (K. V. Keller, Jr.) `a(n) = (10·100^n - 999909·1000^⌊n/2⌋/10000 - 1)/9` for odd `n > 3`, and
  `a(n) = 10111·1000^(n/2)/10000` for even `n > 3` (in `ℚ`).
Checked with python3: the model reproduces all 16 listed terms, and the three claims hold for
`n < 70`; `#eval` of `a` gives the first terms.
-/

namespace OMA.S_oeis_a266838

open PowerSeries

/-- The state of cell `i` at stage `t`. -/
def state : ℕ → ℤ → Bool
  | 0, i => decide (i = 0)
  | t + 1, i =>
      (67 : ℕ).testBit (4 * cond (state t (i - 1)) 1 0 + 2 * cond (state t i) 1 0 +
        cond (state t (i + 1)) 1 0)

/-- A266838(n): cells `-n..n` of stage `n` read as binary digits in base 10. -/
def a (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (2 * n + 1), if state n ((n : ℤ) - j) then 10 ^ j else 0

/-- Barker's recurrence and g.f., and Keller's closed forms, for A266838. -/
theorem main :
    (∀ n : ℕ, 9 < n →
      (a n : ℤ) = 11001 * a (n - 2) - 10011000 * a (n - 4) + 10000000 * a (n - 6)) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) *
        ((1 - X) * (1 + X) * (1 - 100 * X) * (1 + 100 * X) * (1 - 1000 * X ^ 2)) =
      (1 + 100 * X - 9991 * X ^ 2 - 99 * X ^ 3 - 88910 * X ^ 4 - 9990 * X ^ 5 -
        10901100 * X ^ 6 - 99900 * X ^ 7 + 11000000 * X ^ 8 - 1000000 * X ^ 9 : ℚ⟦X⟧)) ∧
    (∀ n : ℕ, 3 < n → Odd n →
      (a n : ℚ) = (10 * 100 ^ n - 999909 * 1000 ^ (n / 2) / 10000 - 1) / 9) ∧
    (∀ n : ℕ, 3 < n → Even n → (a n : ℚ) = 10111 * 1000 ^ (n / 2) / 10000) := by
  sorry

end OMA.S_oeis_a266838
