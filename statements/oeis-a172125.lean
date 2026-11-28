import Mathlib

/-!
# A172125: a(n) = smallest prime of the form n*(n+1)*(n+2)...(n+k-1) - 1, or zero if no such a prime exists.

Source: https://oeis.org/A172125
Credit: @Solfanbtc

`a(n)` (offset 1) is the smallest prime of the form `n (n+1) ⋯ (n+k-1) - 1` (`k ≥ 1`), or 0 if
there is none. Data: 5, 5, 2, 3, 29, 5, 503, 7, ... (e.g. `a(1) = 1·2·3 - 1 = 5`,
`a(3) = 3 - 1 = 2`).

Conjecture (OEIS A172125): no term is zero, i.e. for every `n ≥ 1` some `k ≥ 1` makes
`n (n+1) ⋯ (n+k-1) - 1` prime. (The product is written explicitly as `∏_{i < k} (n + i)`.)
-/

namespace OMA.S_oeis_a172125

/-- Conjecture: A172125 has no zero term. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ (∏ i ∈ Finset.range k, (n + i) - 1).Prime := by
  sorry

end OMA.S_oeis_a172125
