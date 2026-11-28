import Mathlib

/-!
# A114467: Number of decimal digits in the numerator of the 10^n-th harmonic number.

Source: https://oeis.org/A114467
Credit: @Solfanbtc

`H(m) = Σ_{i=1}^{m} 1/i` in lowest terms; `a(n)` (offset 0) is the number of decimal digits of
the numerator of `H(10^n)`, and A114468(n) that of its denominator (`(Nat.digits 10 x).length`).
Data: `a(0..8) = 1, 4, 41, 434, 4346, 43451, 434111, 4342303, 43428680`, and A114468:
`1, 4, 40, 433, 4345, 43450, 434110, 4342302, 43428678`.

Conjecture (Eric Weisstein, as recorded by Natalia L. Skirrow in the entry): for both this
sequence and A114468, `a(n) ~ log_10(e) · 10^n` (`log_10 e = 0.434294…`, A002285), i.e. the
digit counts divided by `10^n` tend to `log_10 e`.
Note: `statements/oeis-a002285.lean` divides the digit counts of `H(10^n)` by `10^(n-1)`, which
by the data tends to `10 · log_10 e` rather than `log_10 e` (an index shift), so it does not
imply the present statement.
-/

namespace OMA.S_oeis_a114467

open Filter Topology

/-- The harmonic number `H(m)`. -/
def H (m : ℕ) : ℚ := ∑ i ∈ Finset.Icc 1 m, (1 : ℚ) / i

/-- The digit counts of the numerator and denominator of `H(10^n)` are `~ log_10(e) · 10^n`. -/
theorem main :
    Tendsto (fun n : ℕ => ((Nat.digits 10 (H (10 ^ n)).num.natAbs).length : ℝ) / 10 ^ n)
      atTop (𝓝 (Real.logb 10 (Real.exp 1))) ∧
    Tendsto (fun n : ℕ => ((Nat.digits 10 (H (10 ^ n)).den).length : ℝ) / 10 ^ n)
      atTop (𝓝 (Real.logb 10 (Real.exp 1))) := by
  sorry

end OMA.S_oeis_a114467
