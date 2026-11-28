import Mathlib

/-!
# A181471: a(n) = number of numbers of the form k^2-1 having n-th prime as largest prime divisor.

Source: https://oeis.org/A181471
Credit: @Solfanbtc

`a(n)` (offset 1) is the number of integers `k ≥ 2` such that the largest prime divisor of
`k^2 - 1` is `prime(n)` (finite by Størmer's theorem): 1, 4, 8, 16, 20, 34, 47, 72, ...
(e.g. `a(1) = 1`: only `3^2 - 1 = 8`; python3 search over `k < 2·10^5` reproduces `a(1..5)`).

Claim (L. A. Brown, Oct 01 2022, OEIS A181471): an effective abc conjecture (`c < rad(abc)^2`)
would imply that `a(24), ..., a(33)` are 2371, 2734, 3360, 4022, 4637, 5575, 6424, 7268, 8351, 9661.
We state the implication, with the effective abc hypothesis: for all coprime positive integers
`a, b` with `a + b = c`, `c < rad(abc)^2`, where `rad` is the product of the distinct prime divisors.
`prime(n)` is `Nat.nth Nat.Prime (n - 1)`; the largest prime divisor of `m ≥ 2` is the maximum of
`m.primeFactors`.
-/

namespace OMA.S_oeis_a181471

/-- The radical of `n`. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- The effective abc conjecture `c < rad(abc)^2`. -/
def EffectiveABC : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c → c < rad (a * b * c) ^ 2

/-- A181471(n): the number of `k ≥ 2` with largest prime divisor of `k^2 - 1` equal to `prime(n)`. -/
noncomputable def A181471 (n : ℕ) : ℕ :=
  {k : ℕ | 2 ≤ k ∧ (k ^ 2 - 1).primeFactors.max = (Nat.nth Nat.Prime (n - 1) : WithBot ℕ)}.ncard

/-- The values `a(24), ..., a(33)` predicted by Brown under effective abc. -/
def predicted : List ℕ := [2371, 2734, 3360, 4022, 4637, 5575, 6424, 7268, 8351, 9661]

/-- Effective abc implies Brown's values. -/
theorem main : EffectiveABC → ∀ i : ℕ, i < 10 → A181471 (24 + i) = predicted.getD i 0 := by
  sorry

end OMA.S_oeis_a181471
