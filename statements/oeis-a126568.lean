import Mathlib

/-!
# A126568: Binomial transform of A026641.

Source: https://oeis.org/A126568
Credit: @Solfanbtc

A026641 (offset 0): `b(n) = Sum_{k=0..n} (-1)^k binomial(2n-k, n)` (a formula of the entry,
R. Choulet), `1, 1, 4, 13, 46, ...`. A126568 is its binomial transform,
`a(n) = Sum_{k=0..n} binomial(n,k) b(k)` (offset 0).

Conjecture (R. J. Mathar, Jun 30 2013): for `n ≥ 4` (the least `n` with all indices
nonnegative),
`4n a(n) + 2(2n-7) a(n-1) + (-163n+267) a(n-2) + 10(23n-58) a(n-3) + 75(-n+3) a(n-4) = 0`.
A python check reproduces %S, %T, %U and confirms the recurrence for `4 ≤ n < 40`.
-/

namespace OMA.S_oeis_a126568

/-- A026641: `b(n) = Sum_{k=0..n} (-1)^k binomial(2n-k, n)`. -/
def b (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * ((2 * n - k).choose n : ℤ)

/-- A126568, the binomial transform of A026641. -/
def a (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * b k

/-- Mathar's recurrence, for `n ≥ 4`. -/
theorem main : ∀ n : ℕ, 4 ≤ n →
    4 * (n : ℤ) * a n + 2 * (2 * (n : ℤ) - 7) * a (n - 1) + (-163 * (n : ℤ) + 267) * a (n - 2)
      + 10 * (23 * (n : ℤ) - 58) * a (n - 3) + 75 * (-(n : ℤ) + 3) * a (n - 4) = 0 := by
  sorry

end OMA.S_oeis_a126568
