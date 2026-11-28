import Mathlib

/-!
# A137281: Numbers k such that T(k) is not divisible by T(i), 1 < i < k, where T(k) = k-th triangular number A000217(k).

Source: https://oeis.org/A137281
Credit: @Solfanbtc

`T(k) = k(k+1)/2`. The terms are the `k ≥ 2` such that no `T(i)` with `1 < i < k` divides `T(k)`:
2, 4, 7, 10, 13, 16, 22, ... (offset 1; `k = 1` is excluded, as in the data).

Conjecture (H. Richman, Mar 05 2025, OEIS %C): `a(n) ~ C n log n` for some constant `C`, in analogy
with the prime number theorem. Stated as: there is `C > 0` with `a(n) / (C n log n) → 1`
(a constant `C ≤ 0` would make `~` meaningless). `a n` is the `n`-th term via `Nat.nth` (0-indexed,
so shifted by one). If there were only finitely many terms, `Nat.nth` would return junk
values and the limit would fail. The conjecture implies infinitely many terms.
-/

namespace OMA.S_oeis_a137281

/-- `k` is a term of A137281. -/
def IsTerm (k : ℕ) : Prop := 2 ≤ k ∧ ∀ i, 1 < i → i < k → ¬ (i * (i + 1) / 2 ∣ k * (k + 1) / 2)

/-- A137281(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsTerm (n - 1)

theorem main : ∃ C : ℝ, 0 < C ∧
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (C * n * Real.log n)) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a137281
