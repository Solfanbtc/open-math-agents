import Mathlib

/-!
# A122955: Numbers k such that although the number of digits in 5^k is larger, the sum of the digits is less than that of the previous power of 5.

Source: https://oeis.org/A122955
Credit: @Solfanbtc

`k ≥ 1` is a term when `5^k` has more decimal digits than `5^(k-1)` but a smaller decimal
digit sum.

Conjecture (Charles R Greathouse IV, Nov 15 2010): the natural density of A122955 is
`log 5 / log 100`, i.e. `#{1 ≤ k ≤ N : k is a term} / N → log 5 / log 100`.
A python check reproduces %S, %T, %U and gives the proportion `0.3500` for `N = 20000`
(`log 5 / log 100 = 0.34948...`).
-/

namespace OMA.S_oeis_a122955

open Filter Topology

/-- `k` is in A122955. -/
def IsTerm (k : ℕ) : Prop :=
  1 ≤ k ∧ (Nat.digits 10 (5 ^ (k - 1))).length < (Nat.digits 10 (5 ^ k)).length ∧
    (Nat.digits 10 (5 ^ k)).sum < (Nat.digits 10 (5 ^ (k - 1))).sum

instance : DecidablePred IsTerm := fun k => by unfold IsTerm; infer_instance

/-- Conjecture: A122955 has natural density `log 5 / log 100`. -/
theorem main : Tendsto (fun N : ℕ =>
      (((Finset.Icc 1 N).filter IsTerm).card : ℝ) / N) atTop
      (𝓝 (Real.log 5 / Real.log 100)) := by
  sorry

end OMA.S_oeis_a122955
