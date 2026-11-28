import Mathlib

/-!
# A244009: Decimal expansion of 1 - log(2).

Source: https://oeis.org/A244009
Credit: @Solfanbtc

Claim (P. Bala, Mar 04 2024, OEIS A244009; "an equivalent continued fraction for 1 - log(2) was
conjectured by the Ramanujan machine"):
`1 - log 2 = 1/(4 - 4/(7 - 12/(10 - ... - 2n(n-1)/((3n+1) - ...))))`.
The partial denominators are `b_n = 3n + 1` and the partial numerators (from the second level on)
`a_n = 2n(n-1)`: `b_1 = 4`, `a_2 = 4`, `b_2 = 7`, `a_3 = 12`, `b_3 = 10`, ...

Conventions. The value of the continued fraction is the limit of its truncations
`cf N = 1/(b_1 - a_2/(b_2 - ... - a_{N+1}/b_{N+1}))`, computed by `tail k d` (the tail starting at
`b_k` with `d` further levels). Python3: the truncations at depth 20 and 80 agree with
`1 - log 2 = 0.30685281944...` to 9 and 16 digits.
-/

namespace OMA.S_oeis_a244009

open Filter Topology

/-- `b_n = 3n + 1`. -/
def b (n : ℕ) : ℝ := 3 * n + 1

/-- `a_n = 2n(n-1)`. -/
def a (n : ℕ) : ℝ := 2 * n * ((n : ℝ) - 1)

/-- `tail k d = b_k - a_{k+1}/(b_{k+1} - ⋯ - a_{k+d}/b_{k+d})`. -/
noncomputable def tail : ℕ → ℕ → ℝ
  | k, 0 => b k
  | k, d + 1 => b k - a (k + 1) / tail (k + 1) d

/-- The truncation of depth `N`. -/
noncomputable def cf (N : ℕ) : ℝ := 1 / tail 1 N

/-- Bala's continued fraction converges to `1 - log 2`. -/
theorem main : Tendsto cf atTop (𝓝 (1 - Real.log 2)) := by
  sorry

end OMA.S_oeis_a244009
