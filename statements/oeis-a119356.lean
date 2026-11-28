import Mathlib

/-!
# A119356: Numbers k such that A000330(k) is squarefree.

Source: https://oeis.org/A119356
Credit: @Solfanbtc

A000330(k) = `0^2 + 1^2 + ... + k^2 = k(k+1)(2k+1)/6`. A119356 lists the `k ≥ 1` for which this
is squarefree (offset 1: `1, 2, 3, 4, 5, 6, 9, 10, ...`).

Conjecture (Amiram Eldar, Sep 24 2024): the asymptotic density of A119356 is
`4 * Product_{p prime} (1 - 3/p^2) = 4 * A206256 = 0.50194792...`.

The infinite product is written as the limit `c` of the partial products over the primes `< N`
(all factors are positive and `Σ 3/p^2` converges, so this limit exists). The density is the
limit of `#{1 ≤ k ≤ N : A000330(k) squarefree} / N`. As a sanity check, the local densities
(`3/4` at `p = 2`, `8/9` at `p = 3`, `1 - 3/p^2` for `p ≥ 5`, since `k`, `k+1`, `2k+1` are
pairwise coprime) multiply to the same constant. The counts quoted in the entry
(`5019478733` up to `10^10`) agree with it.
-/

namespace OMA.S_oeis_a119356

open Filter Topology

/-- A000330(k) = k(k+1)(2k+1)/6. -/
def sqPyr (k : ℕ) : ℕ := k * (k + 1) * (2 * k + 1) / 6

/-- Eldar's conjecture: the density of `{k ≥ 1 : A000330(k) squarefree}` is
`4 * Product_p (1 - 3/p^2)`. -/
theorem main : ∃ c : ℝ,
    Tendsto (fun N : ℕ => ∏ p ∈ N.primesBelow, (1 - 3 / (p : ℝ) ^ 2)) atTop (𝓝 c) ∧
    Tendsto (fun N : ℕ =>
      (((Finset.Icc 1 N).filter fun k => Squarefree (sqPyr k)).card : ℝ) / N) atTop
      (𝓝 (4 * c)) := by
  sorry

end OMA.S_oeis_a119356
