import Mathlib

/-!
# A103784: Minimal n that makes primorial P(k)*n-1 prime, k>=2, n>0.

Source: https://oeis.org/A103784
Credit: @Solfanbtc

`P(k)` is the `k`-th primorial, the product of the first `k` primes (A002110). For `k ≥ 2`
(offset 2), `a(k)` is the least `n > 0` with `P(k)·n - 1` prime. E.g. `P(9)·3 - 1 = 669278609`
is prime, so `a(9) = 3`.

Conjectures (Lei Zhou, OEIS %C). Weak: the sequence is defined for all `k ≥ 2`; this already
follows from Dirichlet's theorem on primes `≡ -1 (mod P(k))`. Strong: `a(k) ≤ prime(k)^2`.
We state the strong conjecture, which contains the weak one: for every `k ≥ 2` there is
`n` with `1 ≤ n ≤ prime(k)^2` and `P(k)·n - 1` prime. Checked in Python for `2 ≤ k ≤ 81`,
which also reproduces the data.
-/

namespace OMA.S_oeis_a103784

/-- `P(k)`, the product of the first `k` primes. -/
noncomputable def P (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

theorem main : ∀ k : ℕ, 2 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ n ≤ (Nat.nth Nat.Prime (k - 1)) ^ 2 ∧
    (P k * n - 1).Prime := by
  sorry

end OMA.S_oeis_a103784
