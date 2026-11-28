import Mathlib

/-!
# A180364: a(n) = sum_{k=0..n} C(n,k)*C(n+k,k)*(2*k+1)^2, where C(m,k) denotes the binomial coefficient m!/(k!*(m-k)!).

Source: https://oeis.org/A180364
Credit: @Solfanbtc

`a(n) = Σ_{k=0}^{n} C(n,k) C(n+k,k) (2k+1)^2` (offset 0): 1, 19, 205, 1839, 14961, ...

Conjecture (Z.-W. Sun, OEIS A180364): the sequence `a(n+1)/a(n)` (`n = 0, 1, ...`) is strictly
decreasing to the limit `3 + 2√2`, and the sequence `a(n+1)^(1/(n+1)) / a(n)^(1/n)`
(`n = 1, 2, 3, ...`) is strictly increasing to the limit 1.
Stated as four claims in `ℝ` (real powers). Python3: both monotonicity claims hold for `n < 300`.
-/

namespace OMA.S_oeis_a180364

open Filter Topology

/-- A180364(n). -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), n.choose k * (n + k).choose k * (2 * k + 1) ^ 2

/-- `a(n+1)/a(n)`. -/
noncomputable def r (n : ℕ) : ℝ := (a (n + 1) : ℝ) / a n

/-- `a(n+1)^(1/(n+1)) / a(n)^(1/n)`. -/
noncomputable def s (n : ℕ) : ℝ :=
  (a (n + 1) : ℝ) ^ (1 / ((n : ℝ) + 1)) / (a n : ℝ) ^ (1 / (n : ℝ))

/-- Sun's conjecture. -/
theorem main :
    StrictAnti r ∧ Tendsto r atTop (𝓝 (3 + 2 * Real.sqrt 2)) ∧
    (∀ n : ℕ, 1 ≤ n → s n < s (n + 1)) ∧ Tendsto s atTop (𝓝 1) := by
  sorry

end OMA.S_oeis_a180364
