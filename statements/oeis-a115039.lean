import Mathlib

/-!
# A115039: a(n) is the greatest k such that A115038(n)^2 + prime(n) is a k-th power.

Source: https://oeis.org/A115039
Credit: @Solfanbtc

A115038(n) is the smallest `x ≥ 1` such that `x^2 + prime(n)` is a perfect power. The programs
search `x` from 1; e.g. `5^2 + 2 = 3^3`. A115039(n) is the greatest exponent `k` such that this
number is a `k`-th power.

Conjecture (Cino Hilliard, OEIS %C, also in A115038): for every prime `p` there are `x, y, n`
with `x^2 + p = y^n`, where `n ≥ 2` (a perfect power) and `x ≥ 1` as in the programs.

Remark: this is elementary. For an odd prime `p`, `((p-1)/2)^2 + p = ((p+1)/2)^2` with
`(p-1)/2 ≥ 1`, and for `p = 2`, `5^2 + 2 = 3^3`. We state it faithfully anyway.
-/

namespace OMA.S_oeis_a115039

theorem main : ∀ p : ℕ, p.Prime → ∃ x y n : ℕ, 1 ≤ x ∧ 2 ≤ n ∧ x ^ 2 + p = y ^ n := by
  sorry

end OMA.S_oeis_a115039
