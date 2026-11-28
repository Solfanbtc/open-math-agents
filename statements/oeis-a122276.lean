import Mathlib

/-!
# A122276: If b(n-1) + b(n-2) < n then a(n) = 0, otherwise a(n) = 1, where b(i) = A096535(i).

Source: https://oeis.org/A122276
Credit: @Solfanbtc

`b = A096535`: `b(0) = b(1) = 1`, `b(n) = (b(n-1) + b(n-2)) mod n` for `n ≥ 2`. For `j ≥ 2`,
`b(j-1) + b(j-2) < 2j`, so `b(j)` is either `b(j-1) + b(j-2)` (when that sum is `< j`) or
`b(j-1) + b(j-2) - j`; A122276(n) is 0 in the first case and 1 in the second.

Conjecture (K. Brockhaus, 2006, in this entry and as conjecture (2) of A096535): `x_n / y_n → 1`,
where `x_n = #{j ≤ n : b(j) = b(j-1) + b(j-2)}` and `y_n = #{j ≤ n : b(j) = b(j-1) + b(j-2) - j}`
(`j` ranges over `2 ≤ j ≤ n`, where the recurrence applies). The entry reports
`x_n / y_n = 0.9999917` for `n = 10^9`. Only conjecture (1) of A096535 is stated upstream
(`OeisA96535.conjecture`, every value occurs infinitely often); this one is not implied by it.
-/

namespace OMA.S_oeis_a122276

open Filter Topology

/-- A096535. -/
def b : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => (b (n + 1) + b n) % (n + 2)

/-- `x_n`: the number of `2 ≤ j ≤ n` with `b(j) = b(j-1) + b(j-2)`. -/
def x (n : ℕ) : ℕ := ((Finset.Icc 2 n).filter fun j => b j = b (j - 1) + b (j - 2)).card

/-- `y_n`: the number of `2 ≤ j ≤ n` with `b(j) = b(j-1) + b(j-2) - j` (in `ℤ`). -/
def y (n : ℕ) : ℕ :=
  ((Finset.Icc 2 n).filter fun j => (b j : ℤ) = b (j - 1) + b (j - 2) - j).card

/-- Brockhaus's conjecture: `x_n / y_n → 1`. -/
theorem main : Tendsto (fun n : ℕ => (x n : ℝ) / y n) atTop (𝓝 1) := by
  sorry

end OMA.S_oeis_a122276
