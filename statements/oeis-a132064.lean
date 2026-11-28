import Mathlib

/-!
# A132064: Numbers multiplied by 4 and written backwards.

Source: https://oeis.org/A132064
Credit: @Solfanbtc

`a(1) = 1` and `a(n) = R(4 a(n-1))`, where `R` reverses the decimal digits (leading zeros of the
reversal dropped; `R(x) = Nat.ofDigits 10 (Nat.digits 10 x).reverse`). Here `a n = f^[n-1] 1`.
Checked with python: this reproduces every term of %S; the number of digits of `a(n)` divided by
`n` is `0.99, 0.999, 0.9997` for `n = 100, 1000, 3000`.

Conjecture (Vaclav Kotesovec, 2020, in the entry): `a(n)^(1/n) → 10`.
-/

namespace OMA.S_oeis_a132064

open Filter Topology

/-- Multiply by `4` and reverse the decimal digits. -/
def f (x : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 (4 * x)).reverse

/-- `a(n)` for `n ≥ 1`. -/
def a (n : ℕ) : ℕ := f^[n - 1] 1

/-- `a(n)^(1/n) → 10`. -/
theorem main : Tendsto (fun n : ℕ => (a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 10) := by
  sorry

end OMA.S_oeis_a132064
