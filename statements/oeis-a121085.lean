import Mathlib

/-!
# A121085: Number of primitive Pythagorean-like triples a^2+b^2=c^2+k for k=-3 with 0<c<=10^n.

Source: https://oeis.org/A121085
Credit: @Solfanbtc

`a(n)` (offset 1) counts the triples of positive integers `(a, b, c)` with `a ≤ b`,
`0 < c ≤ 10^n`, `a^2 + b^2 = c^2 - 3`, and `gcd(a, b, c) = 1`. E.g. `a(1) = 3`: `(2,3,4)`,
`(5,6,8)`, `(4,9,10)`. For `k = -3` primitivity is automatic, since `g = gcd(a,b,c)` gives
`g^2 ∣ 3`, so `g = 1`. Counting with `1 ≤ a ≤ b` reproduces `a(1..3) = 3, 30, 293` (checked in
Python). Requiring `gcd(a, b) = 1` instead would give 29 for `n = 2`, so that is not the
intended meaning. `a 1 = 3` for the Lean definition was checked by `decide`.

Conjecture (T. Piezas III, OEIS %C): `a(n)/10^n → 1/(2√3) = 0.28867...`.
-/

namespace OMA.S_oeis_a121085

/-- A121085(n). -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (10 ^ n) ×ˢ Finset.Icc 1 (10 ^ n) ×ˢ Finset.Icc 1 (10 ^ n)).filter
    (fun t => t.1 ≤ t.2.1 ∧ t.1 ^ 2 + t.2.1 ^ 2 + 3 = t.2.2 ^ 2 ∧
      Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) = 1)).card

theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / 10 ^ n) Filter.atTop
      (nhds (1 / (2 * Real.sqrt 3))) := by
  sorry

end OMA.S_oeis_a121085
