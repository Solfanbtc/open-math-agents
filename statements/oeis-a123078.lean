import Mathlib

/-!
# A123078: Integers that are the arithmetic mean of 1000 consecutive primes.

Source: https://oeis.org/A123078
Credit: @Solfanbtc

The terms are the integer values of `(p(i) + p(i+1) + ... + p(i+999))/1000` (`p(i)` the `i`-th
prime), listed by increasing starting index `i`, as in the Mathematica programs; e.g. the first
term is 10820, from `i = 812`. The window sums strictly increase with `i`, so this is also
increasing order. In Lean, primes are 0-indexed (`Nat.nth Nat.Prime j = p(j+1)`), `start k` is
the `k`-th (0-indexed) starting index whose window sum is divisible by 1000, and
`a n = windowSum (start (n-1)) / 1000` for `n ≥ 1`.

Conjecture (C. R. Greathouse IV, Oct 23 2012, OEIS %F): `a(n) ~ 1000 n log n`, i.e.
`a(n) / (1000 n log n) → 1`. (This presupposes infinitely many terms. If there were finitely
many, `Nat.nth` would return junk values and the limit would fail, which is consistent.)
-/

namespace OMA.S_oeis_a123078

/-- The sum of the 1000 consecutive primes starting at `Nat.nth Nat.Prime i`. -/
noncomputable def windowSum (i : ℕ) : ℕ := ∑ j ∈ Finset.range 1000, Nat.nth Nat.Prime (i + j)

/-- The `k`-th (0-indexed) starting index with integer mean. -/
noncomputable def start (k : ℕ) : ℕ := Nat.nth (fun i => 1000 ∣ windowSum i) k

/-- A123078(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := windowSum (start (n - 1)) / 1000

theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (1000 * n * Real.log n)) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a123078
