import Mathlib

/-!
# A176948: a(n) is the smallest solution x to A176774(x)=n; a(n)=0 if this equation has no solution.

Source: https://oeis.org/A176948
Credit: @Solfanbtc

`N` is an `m`-gonal number (`m ≥ 3`) if `N = P(m, j) = ((m-2) j^2 - (m-4) j)/2` for some index
`j ≥ 1`; A176774(N) is the least `m ≥ 3` such that `N` is `m`-gonal, and A176948(n) is the least
`N` with A176774(N) = `n` (or 0 if none): 3, 4, 5, 0, 7, 8, 24, 27, ...

Conjecture (V. Shevelev, OEIS A176948): for every `n ≥ 4` except `n = 6` there exists an `n`-gonal
number `N` which is not `k`-gonal for any `3 ≤ k < n` (equivalently, `a(6) = 0` is the only zero
of the sequence; every hexagonal number is triangular, so `n = 6` is a true exception).
Polygonal numbers are written as `2N = (m-2) j^2 - (m-4) j` in `ℤ`.
-/

namespace OMA.S_oeis_a176948

/-- `N` is an `m`-gonal number. -/
def IsPolygonal (m N : ℕ) : Prop :=
  ∃ j : ℕ, 1 ≤ j ∧ 2 * (N : ℤ) = ((m : ℤ) - 2) * (j : ℤ) ^ 2 - ((m : ℤ) - 4) * j

/-- Shevelev's conjecture. -/
theorem main : ∀ n : ℕ, 4 ≤ n → n ≠ 6 →
    ∃ N : ℕ, IsPolygonal n N ∧ ∀ k : ℕ, 3 ≤ k → k < n → ¬ IsPolygonal k N := by
  sorry

end OMA.S_oeis_a176948
