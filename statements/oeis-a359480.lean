import Mathlib

/-!
# A359480: Number of Q-isomorphism classes of elliptic curves E/Q with good reduction away from 2 and prime(n).

Source: https://oeis.org/A359480
Credit: @Solfanbtc

`a(n)` (offset 1) is the number of `ℚ`-isomorphism classes of elliptic curves over `ℚ` with good
reduction at every prime `ℓ ∉ {2, prime(n)}`.

Model. An elliptic curve is a `WeierstrassCurve ℚ` with nonzero discriminant; two are
`ℚ`-isomorphic iff they lie in the same orbit of the group `VariableChange ℚ` of admissible
changes of variables. A curve has good reduction at a prime `ℓ` iff some `ℚ`-isomorphic model has
`ℓ`-integral coefficients (no denominator divisible by `ℓ`) and discriminant prime to `ℓ`
(an `ℓ`-integral model with `ℓ ∤ Δ` is then minimal at `ℓ`). `prime(n)` is
`Nat.nth Nat.Prime (n - 1)`.

Conjecture (R. von Känel and B. Matschke, OEIS A359480): `a(n) ≤ a(2) = 752` for all `n ≥ 1`
(`prime(2) = 3`; the value 752 for `S = {2, 3}` is the known count). Both parts are stated.
-/

namespace OMA.S_oeis_a359480

open WeierstrassCurve

/-- All coefficients of `E` are `ℓ`-integral. -/
def IntegralAt (ℓ : ℕ) (E : WeierstrassCurve ℚ) : Prop :=
  ∀ x ∈ ({E.a₁, E.a₂, E.a₃, E.a₄, E.a₆} : Set ℚ), ¬ ℓ ∣ x.den

/-- `E` has good reduction at the prime `ℓ`. -/
def GoodAt (ℓ : ℕ) (E : WeierstrassCurve ℚ) : Prop :=
  ∃ C : VariableChange ℚ, IntegralAt ℓ (C • E) ∧ ¬ (ℓ : ℤ) ∣ (C • E).Δ.num

/-- The `n`-th prime, `prime 1 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A359480(n): isomorphism classes of elliptic curves over `ℚ` with good reduction outside
`{2, prime(n)}`. -/
noncomputable def a (n : ℕ) : ℕ :=
  {O : Set (WeierstrassCurve ℚ) | ∃ E : WeierstrassCurve ℚ, E.Δ ≠ 0 ∧
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ≠ prime n → GoodAt ℓ E) ∧
    O = MulAction.orbit (VariableChange ℚ) E}.ncard

/-- Von Känel–Matschke: `a(n) ≤ a(2) = 752` for every `n ≥ 1`. -/
theorem main : a 2 = 752 ∧ ∀ n : ℕ, 1 ≤ n → a n ≤ a 2 := by
  sorry

end OMA.S_oeis_a359480
