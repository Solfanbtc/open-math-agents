import Mathlib

/-!
# A109089: Decimal expansion of a = f(1) = f(2) with function f(x) from A109087.

Source: https://oeis.org/A109089
Credit: @Solfanbtc

By the entry's formula, `(a, b) = lim_{n → ∞} A^n(1, 1)` with `A(x, y) = (x + y/x, y/x)`
(this is also the PARI program: `b /= a; a += b` repeated, from `a = b = 1`), so
`a = lim x_n` for `(x_0, y_0) = (1, 1)`, `x_{n+1} = x_n + y_n / x_n`, `y_{n+1} = y_n / x_n`.
`a = 2.8155726498893784774595677676731...` (python3, 400 steps at 50 digits, matches the data).

Conjecture (N. Meyberg, in the entry): `a` is transcendental. `main` states that `x_n`
converges (an elementary fact) and that its limit is transcendental over `ℚ`.
-/

namespace OMA.S_oeis_a109089

open Filter Topology

/-- The iterates `A^n(1, 1)`. -/
noncomputable def iter : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | n + 1 => let p := iter n; (p.1 + p.2 / p.1, p.2 / p.1)

/-- Conjecture: `a = lim_{n} (A^n(1, 1)).1` is transcendental. -/
theorem main : ∃ a : ℝ, Tendsto (fun n => (iter n).1) atTop (𝓝 a) ∧ Transcendental ℚ a := by
  sorry

end OMA.S_oeis_a109089
