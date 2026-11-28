import Mathlib

/-!
# A107878: Column 2 of triangle A107876.

Source: https://oeis.org/A107878
Credit: @Solfanbtc

The sequence (offset 0) is determined by its g.f. identity
`1 = Σ_{k ≥ 0} a(k) x^k (1 - x)^((k+1)(k+2)/2)`. Comparing coefficients of `x^n`:
`Σ_{k=0}^{n} a(k) (-1)^(n-k) C((k+1)(k+2)/2, n-k) = [n = 0]`, which determines `a(n)` (the
coefficient of `a(n)` is `C(…, 0) = 1`); `main` quantifies over every `a : ℕ → ℤ` satisfying it.

Conjecture (Benedict W. J. Irwin, in the entry): `a(n)` is given by nested sums,
`a(1) = Σ_{i=1}^{1} 1`, `a(2) = Σ_{i=1}^{1} Σ_{j=1}^{i+2} 1`,
`a(3) = Σ_{i=1}^{1} Σ_{j=1}^{i+2} Σ_{k=1}^{j+3} 1`, …: in general (`n ≥ 1`) `a(n)` is the
number of sequences `(i_1, …, i_n)` with `i_1 = 1` and `1 ≤ i_m ≤ i_{m-1} + m` for `2 ≤ m ≤ n`.
`nested r b m` sums over the remaining `r` indices, the current one ranging over `1..b` and being
the `m`-th; then `a(n) = nested n 1 1`.
Checked with python: both the coefficient recursion and the nested sums give every term of %S,
%T, %U (`a(0..20)`).
-/

namespace OMA.S_oeis_a107878

/-- `nested r b m = Σ_{i=1}^{b} nested (r-1) (i + m + 1) (m + 1)`, and `1` when `r = 0`. -/
def nested : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | r + 1, b, m => ∑ i ∈ Finset.Icc 1 b, nested r (i + m + 1) (m + 1)

/-- The coefficient form of `1 = Σ a(k) x^k (1-x)^((k+1)(k+2)/2)`. -/
def IsGF (a : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1),
      a k * (-1) ^ (n - k) * ((((k + 1) * (k + 2) / 2).choose (n - k) : ℕ) : ℤ) =
    if n = 0 then 1 else 0

/-- Irwin's nested-sum formula for A107878. -/
theorem main : ∀ a : ℕ → ℤ, IsGF a → ∀ n : ℕ, 1 ≤ n → a n = nested n 1 1 := by
  sorry

end OMA.S_oeis_a107878
