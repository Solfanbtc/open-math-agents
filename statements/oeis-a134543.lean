import Mathlib

/-!
# A134543: Triangle read by rows: T(n,k) = Sum_{i=k..n} (i+1-k)*A134541(n,i).

Source: https://oeis.org/A134543
Credit: @Solfanbtc

`A134541(n, i) = M(⌊n/i⌋)`, where `M` is the Mertens function A002321, `M(m) = Σ_{i=1}^{m} μ(i)`.
So `T(n, k) = Σ_{i=k}^{n} (i + 1 - k) M(⌊n/i⌋)` for `1 ≤ k ≤ n` (the PARI program). Rows:
`1; 2, 1; 4, 3, 1; 6, 5, 3, 1; 10, 9, 6, 3, 1; ...`

Conjecture (G. W. Adamson, OEIS %C): the row terms, starting from the right, tend to the
triangular series 1, 3, 6, 10, 15, ... Reading: for each fixed `j ≥ 0`, `T(n, n - j)` is
eventually equal to the triangular number `(j+1)(j+2)/2`. Remark: this is elementary. For
`k > n/2` every `⌊n/i⌋` with `i ≥ k` equals 1, so `T(n, n-j) = (j+1)(j+2)/2` as soon as `n > 2j`.
We state it faithfully anyway. Rows 9 and 12 of `T` were evaluated in Lean and match the
data.
-/

namespace OMA.S_oeis_a134543

open ArithmeticFunction

/-- The Mertens function A002321. -/
def mertens (m : ℕ) : ℤ := ∑ i ∈ Finset.Icc 1 m, (ArithmeticFunction.moebius i : ℤ)

/-- `T(n, k)`. -/
def T (n k : ℕ) : ℤ := ∑ i ∈ Finset.Icc k n, ((i : ℤ) + 1 - k) * mertens (n / i)

theorem main : ∀ j : ℕ, ∃ N : ℕ, ∀ n ≥ N, T n (n - j) = ((j + 1) * (j + 2) / 2 : ℕ) := by
  sorry

end OMA.S_oeis_a134543
