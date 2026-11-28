import Mathlib

/-!
# A121083: Number of primitive Pythagorean-like triples a^2+b^2=c^2+k for k=-2 with 0<c<=10^n.

Source: https://oeis.org/A121083
Credit: @Solfanbtc

`a(n)` (offset 1) counts the triples `(a, b, c)` of positive integers with `a ≤ b`,
`0 < c ≤ 10^n` and `a^2 + b^2 = c^2 - 2`; e.g. `a(1) = 3`: `(1,1,2)`, `(3,5,6)`, `(7,7,10)`.
Every such triple is primitive: a common divisor `d` of `a, b, c` has `d^2 ∣ 2`, so `d = 1`.
So no extra gcd condition is needed. (`a ≥ 1` is automatic, as `c^2 - 2` is never a square for
`c ≥ 2`.) A python brute force with this definition reproduces `a(1), ..., a(5)` =
`3, 19, 182, 1779, 17697`.

Conjecture (Tito Piezas III, entry comment): `a(n)/10^n → 1/(4 sqrt 2) = 0.17677...` as
`n → ∞`.
-/

namespace OMA.S_oeis_a121083

open Filter Topology

/-- `a(n)`: the number of `(a, b, c)` with `1 ≤ a ≤ b`, `1 ≤ c ≤ 10^n`, `a^2 + b^2 + 2 = c^2`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (10 ^ n) ×ˢ (Finset.Icc 1 (10 ^ n) ×ˢ Finset.Icc 1 (10 ^ n))).filter
    fun t => t.1 ≤ t.2.1 ∧ t.1 ^ 2 + t.2.1 ^ 2 + 2 = t.2.2 ^ 2).card

/-- Piezas' conjecture: `a(n)/10^n → 1/(4 sqrt 2)`. -/
theorem main : Tendsto (fun n : ℕ => (a n : ℝ) / 10 ^ n) atTop (𝓝 (1 / (4 * Real.sqrt 2))) := by
  sorry

end OMA.S_oeis_a121083
