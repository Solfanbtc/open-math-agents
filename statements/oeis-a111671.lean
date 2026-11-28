import Mathlib

/-!
# A111671: Smallest prime p > 3 such that p-1 has a prime factor > (p-1)^(n/(n+1)).

Source: https://oeis.org/A111671
Credit: @Solfanbtc

`a(n)` (offset 1) is the least prime `p > 3` such that `p - 1` has a prime factor
`q > (p-1)^(n/(n+1))`: 7, 11, 23, 47, 83, 167, 263, 563, ... (python3 reproduces the first 14
terms, comparing `q^(n+1) > (p-1)^n` exactly).

The entry states two conjectures: (1) every term is a safe prime (A005385); (2)
`a(n+1)/a(n) → 2`. Only (2) is stated here. (1) follows from the conjecture already stated for
A005385 (`OMA.S_oeis_a005385.main`: for `N ≥ 24` there is a safe prime in `(N, 2N)`): if
`p - 1 = c·q` with `q` the largest prime factor, the condition says `c^(n+1) < p - 1`, and `c` is
even, so `c = 2` (a safe prime) unless `p - 1 > 4^(n+1)`; a safe prime `p` with
`2^(n+1) + 1 < p < 2^(n+2) + 2` satisfies the condition and lies below `4^(n+1)` (for `n ≥ 4`,
the data covering `n < 4`), so the least such `p` is a safe prime. (2) is not implied by it.
The 34 listed terms give ratios within `2 · 10^-6` of 2 at the end.
-/

namespace OMA.S_oeis_a111671

open Filter Topology

/-- A111671(n): the least prime `p > 3` such that `p - 1` has a prime factor exceeding
`(p - 1)^(n/(n+1))`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ 3 < p ∧
    ∃ q : ℕ, q.Prime ∧ q ∣ p - 1 ∧ ((p - 1 : ℕ) : ℝ) ^ ((n : ℝ) / (n + 1)) < q}

/-- Conjecture (2): `a(n+1) / a(n) → 2`. -/
theorem main : Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / a n) atTop (𝓝 2) := by
  sorry

end OMA.S_oeis_a111671
