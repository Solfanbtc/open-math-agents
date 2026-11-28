import Mathlib

/-!
# A110734: Let n = a1a2...ak, where the ai are digits. a(n) = least multiple of n of the form a1b1a2b2...b{k-1}ak, obtained by inserting single digits b_i in the gaps; 0 if no such number exists.

Source: https://oeis.org/A110734
Credit: @Solfanbtc

For `n` with decimal digits `a_1 a_2 ⋯ a_k`, the candidates are the `(2k-1)`-digit numbers
`a_1 b_1 a_2 b_2 ⋯ b_{k-1} a_k` (any digits `b_i`). In little-endian digit lists, `N` is a
candidate iff `N` has `2k - 1` digits and its digit at position `2i` is the digit of `n` at
position `i`, for `i < k` (the leading digit of `N` is then `a_1 ≠ 0`). `a(n)` is the least
candidate divisible by `n`, or 0 if there is none: 1, ..., 9, 100, 121, ..., `a(19) = 0`, ...

Conjecture (in the entry): for large `n`, `a(n)` is nonzero, i.e. every sufficiently large `n`
divides one of its candidates. F. T. Adams-Watters (2006, in the entry) argues heuristically against
it (the chance that `a(n) = 0` should stay between `e^(-1/10)` and `e^(-1/100)`), so the
conjecture may well be false. python3 reproduces the data and finds `a(n) = 0` for 530 of the
`n` in `[100, 1000)`, 5305 in `[1000, 10^4)` and 2957 in `[10^4, 2·10^4)`.
-/

namespace OMA.S_oeis_a110734

/-- `N` is obtained from `n` by inserting one digit in each gap between consecutive digits. -/
def IsInterleaving (n N : ℕ) : Prop :=
  (Nat.digits 10 N).length = 2 * (Nat.digits 10 n).length - 1 ∧
    ∀ i < (Nat.digits 10 n).length, (Nat.digits 10 N).getD (2 * i) 0 = (Nat.digits 10 n).getD i 0

/-- Conjecture: `a(n) ≠ 0` for all large `n`. -/
theorem main : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∃ N : ℕ, IsInterleaving n N ∧ n ∣ N := by
  sorry

end OMA.S_oeis_a110734
