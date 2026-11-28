import Mathlib

/-!
# A107655: a(n) is the smallest number m greater than 1 such that phi(m) = d(m)^n, where d(m) is number of positive divisors of m; if there is no such m, a(n)=1.

Source: https://oeis.org/A107655
Credit: @Solfanbtc

For `n ≥ 1` (offset 1), `a(n)` is the least `m > 1` with `φ(m) = d(m)^n`, where `d = τ` counts
divisors, or `1` if there is none. E.g. `a(10) = 1114129`, with
`φ(1114129) = 4^10 = d(1114129)^10`.

Conjecture (M. Alekseyev, May 07 2010, OEIS %C): `d(a(n)) ≤ 12` for all `n` (verified for the
first 102 terms by D. A. Corneth). If `a(n) = 1` the bound holds trivially (`d(1) = 1`). So the
claim is: whenever `m > 1` is the least integer above 1 with `φ(m) = d(m)^n`, then `d(m) ≤ 12`.
-/

namespace OMA.S_oeis_a107655

theorem main : ∀ n m : ℕ, 1 ≤ n → 1 < m → Nat.totient m = m.divisors.card ^ n →
    (∀ m' : ℕ, 1 < m' → m' < m → Nat.totient m' ≠ m'.divisors.card ^ n) →
    m.divisors.card ≤ 12 := by
  sorry

end OMA.S_oeis_a107655
