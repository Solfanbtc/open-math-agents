import Mathlib

/-!
# A318495: Scaled g.f. T(u) = Sum_{n>=0} a(n)*(u/16)^n satisfies 5*(21*u-16)*T + d/du( 4*u*(u-1)*(27*u-32)*T') = 0, and a(0)=1; sequence give

Source: https://oeis.org/A318495
Credit: @Solfanbtc

The sequence (offset 0) is determined by the recurrence recorded in the entry,
`2n^2 a(n) - (59n^2 - 59n + 20) a(n-1) + 12(6n-7)(6n-5) a(n-2) = 0`, with `a(0) = 1`
(at `n = 1` it gives `a(1) = 10`, taking `a(-1) = 0`); this is the coefficient recurrence of the
defining ODE. Data: 1, 10, 120, 1540, 20500, 279480, 3876600, ...
We define `a` in `ℚ` by this recurrence.

Conjecture (OEIS A318495, tested up to `n = 10^6`): for `n > 0`, `a(n) mod 10 = 0`.
Since the statement presupposes that `a(n)` is an integer, we state: for every `n > 0`, `a(n) = 10k`
for some integer `k`. Python3 (exact rationals) confirms the data and the claim for `0 < n < 3000`.
-/

namespace OMA.S_oeis_a318495

/-- A318495 via its recurrence, as rationals. -/
def a : ℕ → ℚ
  | 0 => 1
  | 1 => 10
  | n + 2 =>
      (((59 * ((n : ℚ) + 2) ^ 2 - 59 * ((n : ℚ) + 2) + 20) * a (n + 1) -
        12 * (6 * ((n : ℚ) + 2) - 7) * (6 * ((n : ℚ) + 2) - 5) * a n) / (2 * ((n : ℚ) + 2) ^ 2))

/-- Conjecture: every term after the first is an integer divisible by 10. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ k : ℤ, a n = 10 * k := by
  sorry

end OMA.S_oeis_a318495
