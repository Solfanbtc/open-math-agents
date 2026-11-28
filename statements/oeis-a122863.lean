import Mathlib

/-!
# A122863: Smallest integer not the sum of nonzero powers of previous terms.

Source: https://oeis.org/A122863
Credit: @Solfanbtc

`a(1) = 1`, and `a(n)` is the least positive integer that is not a sum `Σ_{x ∈ T} x^(e_x)` over a
nonempty set `T` of previous terms with exponents `e_x ≥ 1` (at most one power of each previous
term, as in the entry). `terms n` is the list `[a(1), …, a(n+1)]`.
Checked with python (brute force): this reproduces `a(1..15)` of %S.

Conjecture (Ya-Ping Lu, 2022, in the entry): `lim a(n+1)/a(n) = e` and `lim a(n)/e^(n-1) = 1`.
Both limits are stated. (With the terms added in 2026, `a(n)/e^(n-1)` is `0.12, 0.42, 3.23, 4.96`
for `n = 15, 20, 25, 27`.)
-/

namespace OMA.S_oeis_a122863

open Filter Topology

/-- `m` is a sum of nonzero powers of distinct elements of `S`. -/
def Representable (S : Finset ℕ) (m : ℕ) : Prop :=
  ∃ T ⊆ S, T.Nonempty ∧ ∃ e : ℕ → ℕ, (∀ x ∈ T, 1 ≤ e x) ∧ m = ∑ x ∈ T, x ^ e x

/-- `terms n = [a(1), …, a(n+1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => terms n ++ [sInf {m : ℕ | 0 < m ∧ ¬ Representable (terms n).toFinset m}]

/-- `a(n)` for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).getD (n - 1) 0

/-- `a(n+1)/a(n) → e` and `a(n)/e^(n-1) → 1`. -/
theorem main :
    Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / a n) atTop (𝓝 (Real.exp 1)) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / Real.exp ((n : ℝ) - 1)) atTop (𝓝 1) := by
  sorry

end OMA.S_oeis_a122863
