import Mathlib

/-!
# A122270: Numbers m such that the numerator of the Bernoulli number B(m) is divisible by a cube.

Source: https://oeis.org/A122270
Credit: @Solfanbtc

Conjecture (entry comment, A. Adamchuk): for every regular prime `p > 3` and every `k > 0`,
(1) the numerator of `B(2 p^k)` is divisible by `p^k`;
(2) `m = 2 p^k` is the smallest index whose Bernoulli numerator is divisible by `p^k`;
(3) every `m` whose Bernoulli numerator is divisible by `p^k` has the form `m = 2 s p^k`, `s > 0`.

Minimal fix: indices are restricted to even `m > 0`. For odd `m ≥ 3`, `B(m) = 0`, whose numerator
is divisible by everything, so (2) and (3) fail literally (e.g. `m = 3`); the entry concerns the
nonzero Bernoulli numbers. `B(0) = 1` is excluded by `m > 0`. Mathlib's `bernoulli` (with
`B(1) = -1/2`) agrees with the usual `B(m)` for even `m`. With this fix, (2) follows from (1)
and (3), but all three are stated.

A regular prime is defined as in formal-conjectures (`Wikipedia/RegularPrimes.lean`): `p` is
coprime to the class number of the `p`-th cyclotomic field. A python check with exact rationals
confirms (1)-(3) for `p = 5, 7, 11, 13`, `k = 1, 2` and even `m ≤ 260`.
(Remark: (1) and (3) are expected to follow from Adams' theorem and the Kummer congruences.)
-/

namespace OMA.S_oeis_a122270

open scoped NumberField

/-- `p` is a regular prime: `p` is coprime to the class number of `ℚ(ζ_p)`. -/
noncomputable def IsRegularPrime (p : ℕ) [Fact p.Prime] : Prop :=
  p.Coprime <| Fintype.card <| ClassGroup (𝓞 <| CyclotomicField p ℚ)

/-- Adamchuk's conjecture on `p^k` dividing Bernoulli numerators, for regular primes `p > 3`. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime], 3 < p → IsRegularPrime p → ∀ k : ℕ, 0 < k →
    ((p : ℤ) ^ k ∣ (bernoulli (2 * p ^ k)).num) ∧
    (∀ m : ℕ, 0 < m → Even m → m < 2 * p ^ k → ¬ (p : ℤ) ^ k ∣ (bernoulli m).num) ∧
    (∀ m : ℕ, 0 < m → Even m → (p : ℤ) ^ k ∣ (bernoulli m).num →
      ∃ s : ℕ, 0 < s ∧ m = 2 * s * p ^ k) := by
  sorry

end OMA.S_oeis_a122270
