import Mathlib

/-!
# A136774: n! never ends in this many 0's in base 16.

Source: https://oeis.org/A136774
Credit: @Solfanbtc

The number of trailing zeros of `n!` in base 16 is `⌊v₂(n!)/4⌋`. The terms (offset 1, increasing)
are the `m ≥ 0` that are never equal to this number: 62, 94, 110, 118, 126, 158, ...

Conjecture (C. R. Greathouse IV, Sep 22 2016, OEIS %F): `a(n) ~ 16n`, i.e. `a(n)/(16n) → 1`
(true with probability 1 in a random model). In Python, using `n!` for `n < 2^22`,
the data are reproduced and `a(65531)/(16·65531) = 1.00006`. `a n` is the `n`-th term via
`Nat.nth` (0-indexed, so shifted by one). There are infinitely many terms: `v₂(n!)` jumps by
`v₂(n) ≥ 8` at multiples of `2^8`, which skips a value of `⌊v₂(n!)/4⌋`.
-/

namespace OMA.S_oeis_a136774

/-- `m` is never the number of trailing zeros of `n!` in base 16. -/
def IsTerm (m : ℕ) : Prop := ∀ n : ℕ, (n.factorial).factorization 2 / 4 ≠ m

/-- A136774(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsTerm (n - 1)

theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (16 * n)) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a136774
