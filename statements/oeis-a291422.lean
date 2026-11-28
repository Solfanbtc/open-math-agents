import Mathlib

/-!
# A291422: List of pairs of amicable numbers (m,n) where the sum of the pair is divisible by 10.

Source: https://oeis.org/A291422
Credit: @Solfanbtc

An amicable pair is `(m, n)` with `m < n` and `σ(m) = σ(n) = m + n` (each is the sum of the
proper divisors of the other). Amicable pairs are listed by their smaller member (A002025); the
smaller members of different pairs are distinct.

Conjecture (OEIS A291422; data corrected by P. Zimmermann, 2019): as the number of amicable pairs
considered tends to infinity, the proportion of pairs whose sum `m + n` is divisible by 10 tends to
100%. Since the smaller members are distinct, "the first `k` pairs" and "the pairs with smaller
member `≤ N`" give the same sequence of proportions, so we state:
`#{pairs, m ≤ N, 10 ∣ m + n} / #{pairs, m ≤ N} → 1` as `N → ∞`.
(This forces infinitely many amicable pairs, since the first pair `220 + 284 = 504` is not
divisible by 10.)
-/

namespace OMA.S_oeis_a291422

open ArithmeticFunction Filter Topology

/-- `(m, n)` is an amicable pair with `m < n`. -/
def IsAmicablePair (m n : ℕ) : Prop :=
  m < n ∧ ArithmeticFunction.sigma 1 m = m + n ∧ ArithmeticFunction.sigma 1 n = m + n

/-- The amicable pairs with smaller member at most `N`. -/
def pairsUpTo (N : ℕ) : Set (ℕ × ℕ) := {p | IsAmicablePair p.1 p.2 ∧ p.1 ≤ N}

/-- Conjecture: the proportion of amicable pairs whose sum is divisible by 10 tends to 1. -/
theorem main :
    Tendsto (fun N : ℕ => ({p | p ∈ pairsUpTo N ∧ 10 ∣ p.1 + p.2}.ncard : ℝ) /
      (pairsUpTo N).ncard) atTop (𝓝 1) := by
  sorry

end OMA.S_oeis_a291422
