import Mathlib

/-!
# A130654: Exponent m such that 2^m = A092505(n) = A002430(n) / A046990(n).

Source: https://oeis.org/A130654
Credit: @Solfanbtc

A002430(n) is the numerator of `[x^(2n-1)] tan x`, and A046990(n) is the numerator of
`[x^(2n)] log(1/cos x)`, for `n ≥ 1`. Then `A092505(n) = A002430(n) / A046990(n)`:
1, 1, 2, 1, 2, 2, 2, 1, ... In Lean `tan x = sin x / cos x` as a power series over `ℚ`. Since
`d/dx log(1/cos x) = tan x` and `log(1/cos 0) = 0`, `[x^(2n)] log(1/cos x) = [x^(2n-1)] tan x / (2n)`.
Numerators are taken in absolute value (all these coefficients are positive). `R n` is the
rational quotient `A092505(n)`, and A130654(n) is `m` with `2^m = R n`.

Conjectures (A. Adamchuk, OEIS %C), all stated, joined by `∧`:
1. `A092505(n)` is always a power of 2 (so A130654 is well defined).
2. `a(n) = 0` iff `n` is a power of 2, i.e. `R n = 1` iff `n` is a power of 2.
3. It appears that `a(2k+1) = 1` for `k > 0`: `R (2k+1) = 2`.
4. The least index `k` with `a(k) = m` is A131262(m), conjectured to equal
   `σ(2^m) φ(2^m) = 2^(2m) - ⌊2^m/2⌋` (1, 3, 14, 60, 248, 1008, ...).
The other comment, that these least indices coincide with A006502, already fails at `m = 4`
(248 vs 279), and is not stated. All four were checked in Python for `n < 1100`.
-/

namespace OMA.S_oeis_a130654

open PowerSeries

/-- The Taylor coefficient `[x^k] tan x`. -/
noncomputable def tanCoeff (k : ℕ) : ℚ := coeff k (sin ℚ * (cos ℚ)⁻¹)

/-- `A092505(n) = A002430(n) / A046990(n)` as a rational number. -/
noncomputable def R (n : ℕ) : ℚ :=
  ((tanCoeff (2 * n - 1)).num.natAbs : ℚ) / ((tanCoeff (2 * n - 1) / (2 * n)).num.natAbs : ℚ)

theorem main :
    (∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, R n = 2 ^ m) ∧
    (∀ n : ℕ, 1 ≤ n → (R n = 1 ↔ ∃ j : ℕ, n = 2 ^ j)) ∧
    (∀ k : ℕ, 1 ≤ k → R (2 * k + 1) = 2) ∧
    (∀ m : ℕ, IsLeast {n : ℕ | 1 ≤ n ∧ R n = 2 ^ m} (4 ^ m - 2 ^ m / 2)) := by
  sorry

end OMA.S_oeis_a130654
