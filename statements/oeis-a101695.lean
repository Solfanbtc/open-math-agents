import Mathlib

/-!
# A101695: a(n) = n-th n-almost prime.

Source: https://oeis.org/A101695
Credit: @Solfanbtc

An `n`-almost prime is a positive integer with exactly `n` prime factors counted with
multiplicity (`m.primeFactorsList.length = n`). `a(n)` (`n ≥ 1`) is the `n`-th of them, i.e.
`Nat.nth` at index `n - 1`. Checked with python: this reproduces `a(1..19)` of %S, %T.
(A078841, stated in `statements/oeis-a078841.lean`, is the `(n+1)`-st `n`-almost prime, a
different sequence.)

Conjectures (in the entry), both stated in `main`:
1. (Robert G. Wilson v, 2007) `a(n+1) / a(n) → 2`;
2. (Charles R Greathouse IV, 2012, "stronger conjecture") `a(n) / (n · 2^n)` is polylogarithmic
   in `n`: there are reals `b < c` with `(log n)^b < a(n) / (n · 2^n) < (log n)^c` for all large
   enough `n`.
-/

namespace OMA.S_oeis_a101695

open Filter Topology

/-- `a(n)`: the `n`-th `n`-almost prime (`n ≥ 1`). -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth (fun m => 1 ≤ m ∧ m.primeFactorsList.length = n) (n - 1)

/-- `a(n+1)/a(n) → 2`, and `a(n)/(n 2^n)` lies between two powers of `log n` eventually. -/
theorem main :
    Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / a n) atTop (𝓝 2) ∧
    ∃ b c : ℝ, b < c ∧ ∀ᶠ n : ℕ in atTop,
      Real.log n ^ b < (a n : ℝ) / (n * 2 ^ n) ∧ (a n : ℝ) / (n * 2 ^ n) < Real.log n ^ c := by
  sorry

end OMA.S_oeis_a101695
