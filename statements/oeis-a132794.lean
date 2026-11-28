import Mathlib

/-!
# A132794: Numbers n such that sigma(phi(n)) -phi(n) -1 = phi(sigma(n) -n -1).

Source: https://oeis.org/A132794
Credit: @Solfanbtc

`n` is a term when `σ(φ(n)) - φ(n) - 1 = φ(σ(n) - n - 1)` (`σ(m) - m - 1` is the sum of the
proper divisors of `m` other than `1`, A048050). For prime `n` the right side would be `φ(0)`; the
data omit `n = 3`, where `σ(φ(3)) - φ(3) - 1 = 0 = φ(0)` under the convention `φ(0) = 0`, so the
argument of `φ` is required to be positive, `σ(n) - n - 1 ≥ 1` (i.e. `n` composite); the left side
is computed in `ℤ` (it is `-1` for `φ(n) = 1`). Checked with python: the terms `≤ 1.1 · 10^6` are
exactly `8, 16, 64, 256, 16384, 262144, 1048576`, as in %S.

The entry proves (Jon Maiga) that every `2^(p+1)` with `2^p - 1` prime (`p` in A000043) is a term.
Conjecture (Jon Maiga, 2018, in the entry): `a(n) = 2^(A000043(n) + 1)`, i.e. these are all the
terms: `n` is a term iff `n = 2^(p+1)` for some `p` with `2^p - 1` prime.
-/

namespace OMA.S_oeis_a132794

/-- The sum of divisors `σ(m)`. -/
def sig (m : ℕ) : ℕ := ArithmeticFunction.sigma 1 m

/-- `n` is a term of A132794. -/
def IsTerm (n : ℕ) : Prop :=
  n + 2 ≤ sig n ∧
    ((sig (Nat.totient n) : ℤ) - Nat.totient n - 1 = (Nat.totient (sig n - n - 1) : ℤ))

/-- The terms are exactly the `2^(p+1)` with `2^p - 1` a Mersenne prime. -/
theorem main : ∀ n : ℕ, IsTerm n ↔ ∃ p : ℕ, (2 ^ p - 1).Prime ∧ n = 2 ^ (p + 1) := by
  sorry

end OMA.S_oeis_a132794
