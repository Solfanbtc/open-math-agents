import Mathlib

/-!
# A133470: Numbers k > 1 for which floor(b(k)) = floor(b(k-1)), where b(m) = Sum_{j=1..m} (j/(j+2)).

Source: https://oeis.org/A133470
Credit: @Solfanbtc

`b(m) = Σ_{j=1}^{m} j/(j+2)` (a rational number). The terms, in increasing order (offset 1), are
the `k > 1` with `⌊b(k)⌋ = ⌊b(k-1)⌋`: 2, 5, 9, 17, 29, 49, 81, ... (recomputed in Python with
exact rationals up to 2757, matching the data).

Conjecture (P. Lallouet, OEIS %C): `lim_{n → ∞} a(n)/a(n-1) = √e`. In Lean `a n` is the
`n`-th term, `Nat.nth` with 0-indexing shifted by one, and the limit is stated as
`a(n+1)/a(n) → √e`. (If there were only finitely many terms, `Nat.nth` would give junk values and
the limit would fail. Since `b(k) = k + 3 - 2H(k+2)` and `H` diverges, there are infinitely many.)
-/

namespace OMA.S_oeis_a133470

/-- `b(m) = Σ_{j=1}^{m} j/(j+2)`. -/
def b (m : ℕ) : ℚ := ∑ j ∈ Finset.Icc 1 m, (j : ℚ) / (j + 2)

/-- `k` is a term. -/
def IsTerm (k : ℕ) : Prop := 1 < k ∧ ⌊b k⌋ = ⌊b (k - 1)⌋

/-- A133470(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsTerm (n - 1)

theorem main :
    Filter.Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / a n) Filter.atTop
      (nhds (Real.sqrt (Real.exp 1))) := by
  sorry

end OMA.S_oeis_a133470
