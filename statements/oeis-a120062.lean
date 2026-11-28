import Mathlib

/-!
# A120062: Number of triangles with integer sides a <= b <= c having integer inradius n.

Source: https://oeis.org/A120062
Credit: @Solfanbtc

For a triangle with sides `a, b, c` and semiperimeter `s`, Heron's formula gives the inradius
`r` by `r^2 = (s-a)(s-b)(s-c)/s`. Multiplying by `8s = 4(a+b+c)`, the triangle has inradius
`n` iff `4 n^2 (a+b+c) = (b+c-a)(a+c-b)(a+b-c)`, with the triangle inequality `c < a + b`
for `a ≤ b ≤ c` (all factors are then positive).

Claim (entry comment, stated there as conjectured): the longest possible side `c` of a
triangle with integer sides and inradius `n` is A057721(n) = `n^4 + 3n^2 + 1`, attained by
`(n^2 + 2, n^4 + 2n^2 + 1, n^4 + 3n^2 + 1)` (D. W. Wilson). The entry A057721 records that this
was proved by Joseph Myers (Jun 11 2006), so this is a known result. A brute-force python check
confirms it, and the counts 1, 5, 13 of A120062, for `n = 1, 2, 3`.
-/

namespace OMA.S_oeis_a120062

/-- `(a, b, c)` with `a ≤ b ≤ c` is a nondegenerate triangle with inradius `n`. -/
def IsTri (n a b c : ℤ) : Prop :=
  0 < a ∧ a ≤ b ∧ b ≤ c ∧ c < a + b ∧
    4 * n ^ 2 * (a + b + c) = (b + c - a) * (a + c - b) * (a + b - c)

/-- For every `n ≥ 1`, the longest side of an integer triangle with inradius `n` is at most
`n^4 + 3n^2 + 1`, and this value is attained. -/
theorem main : ∀ n : ℤ, 1 ≤ n →
    IsGreatest {c : ℤ | ∃ a b : ℤ, IsTri n a b c} (n ^ 4 + 3 * n ^ 2 + 1) := by
  sorry

end OMA.S_oeis_a120062
