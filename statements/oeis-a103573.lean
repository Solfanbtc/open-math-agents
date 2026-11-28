import Mathlib

/-!
# A103573: a(n) is the least integer such that floor(a(n)^(1/2)-a(n)^(1/3)) = n.

Source: https://oeis.org/A103573
Credit: @Solfanbtc

`a(n)` is the least nonnegative integer `k` with `floor(k^(1/2) - k^(1/3)) = n` (offset 0,
`a(0) = 0`). Real cube roots of negative integers are not used, so `k` ranges over `ℕ`.

Conjecture (Robert Israel, Jul 06 2026): with
`C(n) = ceiling(n^2 + 2 n^(5/3) + 7/3 n^(4/3) + 2 n + 110/81 n^(2/3) + 182/243 n^(1/3))`,
`a(n)` is either `C(n)` or `C(n) + 1`, for every `n ≥ 0`.

The statement asserts, for each `n`, that `C(n)` or `C(n) + 1` is the least element of
`{k | floor(k^(1/2) - k^(1/3)) = n}` (this includes that such a `k` exists). The argument of
the ceiling is nonnegative, so `Nat.ceil` is the usual ceiling. A python check for
`n < 1500` confirms the claim and all terms of %S, %T, %U.
-/

namespace OMA.S_oeis_a103573

/-- `f k = k^(1/2) - k^(1/3)`. -/
noncomputable def f (k : ℕ) : ℝ := Real.sqrt k - (k : ℝ) ^ ((1 : ℝ) / 3)

/-- Israel's approximation `C(n)`. -/
noncomputable def C (n : ℕ) : ℕ :=
  ⌈(n : ℝ) ^ 2 + 2 * (n : ℝ) ^ ((5 : ℝ) / 3) + 7 / 3 * (n : ℝ) ^ ((4 : ℝ) / 3) + 2 * n
    + 110 / 81 * (n : ℝ) ^ ((2 : ℝ) / 3) + 182 / 243 * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊

/-- Conjecture: `a(n) ∈ {C(n), C(n) + 1}` for every `n`. -/
theorem main : ∀ n : ℕ,
    IsLeast {k : ℕ | ⌊f k⌋ = (n : ℤ)} (C n) ∨ IsLeast {k : ℕ | ⌊f k⌋ = (n : ℤ)} (C n + 1) := by
  sorry

end OMA.S_oeis_a103573
