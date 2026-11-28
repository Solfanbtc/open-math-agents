import Mathlib

/-!
# A123071: Bishops on a 2n+1 X 2n+1 board (see Robinson paper for details).

Source: https://oeis.org/A123071
Credit: @Solfanbtc

The entry's programs (R. J. Mathar's Maple, and the Mathematica version) compute
`a(n) = B(n) B(n+1)`, where `B` is A000898 replicated (`1, 1, 2, 2, 6, 6, 20, 20, 76, ...`),
i.e. `B(n) = A000898(floor(n/2))`, with A000898: `c(0) = 1`, `c(1) = 2`,
`c(m+2) = 2 c(m+1) + 2(m+1) c(m)`. This reproduces all terms of %S, %T, %U, and is the
definition used here (offset 0).

Conjecture (R. J. Mathar, Apr 02 2017): for `n ≥ 7` (the least `n` with all indices
nonnegative),
`2a(n) + a(n-1) - 2n a(n-2) + (-n-10) a(n-3) - 2(n-2)(n+2) a(n-4) + (-n^2-2n+23) a(n-5)
  + 2(n-5)(n^2-7n+11) a(n-6) + (n-6)(n-5)^2 a(n-7) = 0`.
A python check confirms it for `7 ≤ n < 60`.
-/

namespace OMA.S_oeis_a123071

/-- A000898: `c(0) = 1`, `c(1) = 2`, `c(m+2) = 2 c(m+1) + 2(m+1) c(m)`. -/
def c : ℕ → ℤ
  | 0 => 1
  | 1 => 2
  | (m + 2) => 2 * c (m + 1) + 2 * ((m : ℤ) + 1) * c m

/-- `a(n) = B(n) B(n+1)` with `B(n) = c(floor(n/2))`. -/
def a (n : ℕ) : ℤ := c (n / 2) * c ((n + 1) / 2)

/-- Mathar's recurrence, for `n ≥ 7`. -/
theorem main : ∀ n : ℕ, 7 ≤ n →
    let m : ℤ := n
    2 * a n + a (n - 1) - 2 * m * a (n - 2) + (-m - 10) * a (n - 3)
      - 2 * (m - 2) * (m + 2) * a (n - 4) + (-m ^ 2 - 2 * m + 23) * a (n - 5)
      + 2 * (m - 5) * (m ^ 2 - 7 * m + 11) * a (n - 6) + (m - 6) * (m - 5) ^ 2 * a (n - 7) = 0 := by
  sorry

end OMA.S_oeis_a123071
