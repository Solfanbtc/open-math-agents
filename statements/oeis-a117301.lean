import Mathlib

/-!
# A117301: a(n) = prime(n+3)*prime(n) - prime(n+1)*prime(n+2).

Source: https://oeis.org/A117301
Credit: @Solfanbtc

`a(n) = prime(n+3) prime(n) - prime(n+1) prime(n+2)` (offset 1, `prime(1) = 2`). Let `P(n)` and
`N(n)` be the numbers of positive and of negative terms among `a(1), ..., a(n)`. The entry
tabulates `P(n)/N(n)`: 0.515 (`n = 10^2`), 0.709, 0.802, 0.838, 0.863 (`n = 10^6`).

Conjecture (Cino Hilliard, entry comment): this ratio converges. Stated: `P(n)/N(n)` tends to
some real limit (`N(n) ≥ 1` for `n ≥ 1`, since `a(1) = -1`).

Not stated: the companion claim that infinitely many terms have absolute value 12. With gaps
`2, 4, 2` (prime quadruplets `p, p+2, p+6, p+8`) one gets `a(n) = -12`, so that claim follows
from the prime k-tuples (Dickson) conjecture. C. Kimberling's further remarks (positions of
`-12` given by A064026, and multiples of `-12k`) are only loosely formulated. A python check
reproduces %S, %T, %U and the tabulated ratios.
-/

namespace OMA.S_oeis_a117301

open Filter Topology

/-- `prime(n)`, the `n`-th prime (`n ≥ 1`). -/
noncomputable def prime (n : ℕ) : ℤ := Nat.nth Nat.Prime (n - 1)

/-- `a(n) = prime(n+3) prime(n) - prime(n+1) prime(n+2)`. -/
noncomputable def a (n : ℕ) : ℤ := prime (n + 3) * prime n - prime (n + 1) * prime (n + 2)

open Classical in
/-- Hilliard's conjecture: the ratio of positive to negative terms among `a(1..n)` converges. -/
theorem main : ∃ L : ℝ, Tendsto (fun n : ℕ =>
    (((Finset.Icc 1 n).filter fun i => 0 < a i).card : ℝ) /
      ((Finset.Icc 1 n).filter fun i => a i < 0).card) atTop (𝓝 L) := by
  sorry

end OMA.S_oeis_a117301
