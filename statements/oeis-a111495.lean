import Mathlib

/-!
# A111495: Floor of 10^n/Li(10^n) - 1.

Source: https://oeis.org/A111495
Credit: @Solfanbtc

`a(n) = ⌊10^n / Li(10^n) - 1⌋` (offset 1), with `Li(x) = ∫_2^x dt / log t` as in the entry's
formula section. (The entry's PARI program uses instead `li(x) = Li(x) + li(2)`, the integral from
0 in the principal value sense; python3 with 1200-digit arithmetic finds that both conventions
give exactly the 64 listed terms 0, 2, 4, 7, 9, 11, 14, ...)

Conjecture (C. Hilliard, 2005, in the entry): the difference between successive terms is between
2 and 3, i.e. `2 ≤ a(n+1) - a(n) ≤ 3` for all `n ≥ 1` (python3: the differences take only the
values 2 and 3 for `n < 64`; `10^n / Li(10^n)` increases by about `log 10 ≈ 2.3026` per step).
-/

namespace OMA.S_oeis_a111495

open Real MeasureTheory

/-- The offset logarithmic integral `Li(x) = ∫_2^x dt / log t`. -/
noncomputable def Li (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / Real.log t

/-- A111495(n) = ⌊10^n / Li(10^n) - 1⌋. -/
noncomputable def a (n : ℕ) : ℤ := ⌊(10 : ℝ) ^ n / Li ((10 : ℝ) ^ n) - 1⌋

/-- Conjecture: successive differences are 2 or 3. -/
theorem main : ∀ n : ℕ, 1 ≤ n → 2 ≤ a (n + 1) - a n ∧ a (n + 1) - a n ≤ 3 := by
  sorry

end OMA.S_oeis_a111495
