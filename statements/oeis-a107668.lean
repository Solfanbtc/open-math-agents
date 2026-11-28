import Mathlib

/-!
# A107668: Column 0 of triangle A107667.

Source: https://oeis.org/A107668
Credit: @Solfanbtc

A107667 is the lower triangular matrix `T` with `T = D + SHIFT_LEFT(T^2)`, `D = diag(1, 2, 3, …)`:
`T(n, n) = n + 1` and, for `k < n`, `T(n, k) = (T^2)(n, k+1) = Σ_{i=k+1}^{n} T(n, i) T(i, k+1)`
(as in John Tromp's program); these equations determine `T` (row by row, from the diagonal
leftwards). `a(n) = T(n, 0)`. `main` quantifies over every `T` satisfying them.

Conjecture (Mikhail Kurkov, 2026, in the entry): `a(n) = (n+1) · P(n+1, n+1)`, where `P(n, k)`
(`1 ≤ k ≤ n`) is given by `P(n, 1) = 1`, `P(n, k) = P(n-1, k) + n · P(n, k-1)` for `1 < k < n`,
and `P(n, n) = n · P(n, n-1)` (`n ≥ 2`); these also determine `P`, and `main` quantifies over every
such `P`. Checked with python: both `T(n, 0)` and `(n+1) P(n+1, n+1)` reproduce every term of %S,
%T, %U (`a(0..17)`).
-/

namespace OMA.S_oeis_a107668

/-- `T = D + SHIFT_LEFT(T^2)`, entrywise on the lower triangle. -/
def IsT (T : ℕ → ℕ → ℤ) : Prop :=
  ∀ n : ℕ, T n n = n + 1 ∧
    ∀ k : ℕ, k < n → T n k = ∑ i ∈ Finset.Icc (k + 1) n, T n i * T i (k + 1)

/-- Kurkov's recurrence for `P(n, k)`, `1 ≤ k ≤ n`. -/
def IsP (P : ℕ → ℕ → ℤ) : Prop :=
  (∀ n : ℕ, 1 ≤ n → P n 1 = 1) ∧
    (∀ n k : ℕ, 1 < k → k < n → P n k = P (n - 1) k + n * P n (k - 1)) ∧
    (∀ n : ℕ, 2 ≤ n → P n n = n * P n (n - 1))

/-- `a(n) = T(n, 0) = (n+1) · P(n+1, n+1)`. -/
theorem main : ∀ T P : ℕ → ℕ → ℤ, IsT T → IsP P →
    ∀ n : ℕ, T n 0 = (n + 1) * P (n + 1) (n + 1) := by
  sorry

end OMA.S_oeis_a107668
