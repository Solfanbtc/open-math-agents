import Mathlib

/-!
# A128318: G.f.: A(x) = 1+x*(1+2x*(1+3x*(...(1+n*x*(...)^2)^2...)^2)^2)^2.

Source: https://oeis.org/A128318
Credit: @Solfanbtc

The g.f. is `A_1(x)`, where `A_m(x) = 1 + m x A_{m+1}(x)^2` for `m ≥ 1` (as in the entry's
example: `A = 1 + x B^2`, `B = 1 + 2x C^2`, …). The coefficient `T(m, n) = [x^n] A_m(x)` depends only
on finitely many levels: `T(m, 0) = 1` and `T(m, n+1) = m Σ_{i=0}^{n} T(m+1, i) T(m+1, n-i)`
(`IsT`; these equations determine `T`, and `main` quantifies over every `T` satisfying them).
`a(n) = T(1, n)`. Checked with python: this reproduces every term of %S (`a(0..10)`) and the
example rows `B, C, …`; `a(n) / (n! (8/3)^n / √n)` is `0.702, 0.743, 0.777, 0.805` for
`n = 50, 100, 200, 400`.

Conjecture (Vaclav Kotesovec, 2016, in the entry): `a(n) ~ n! (8/3)^n / √n`, i.e. the ratio of
`a(n)` to `n! (8/3)^n / √n` tends to `1` (no constant factor is given).
-/

namespace OMA.S_oeis_a128318

open Filter Topology

/-- The coefficient recurrence of `A_m(x) = 1 + m x A_{m+1}(x)^2`. -/
def IsT (T : ℕ → ℕ → ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → T m 0 = 1 ∧
    ∀ n : ℕ, T m (n + 1) = m * ∑ i ∈ Finset.range (n + 1), T (m + 1) i * T (m + 1) (n - i)

/-- `a(n) ~ n! (8/3)^n / √n`. -/
theorem main : ∀ T : ℕ → ℕ → ℕ, IsT T →
    Tendsto (fun n : ℕ => (T 1 n : ℝ) / ((n.factorial : ℝ) * (8 / 3) ^ n / Real.sqrt n))
      atTop (𝓝 1) := by
  sorry

end OMA.S_oeis_a128318
