import Mathlib

/-!
# A131749: Triangle of successive absolute differences of semiprimes.

Source: https://oeis.org/A131749
Credit: @Solfanbtc

Row 0 of the table is the sequence of semiprimes `s_0 = 4, s_1 = 6, s_2 = 9, 10, 14, ...`
(A001358, numbers with exactly two prime factors counted with multiplicity), and row `r + 1`
lists the absolute differences of consecutive terms of row `r`: `t(0, c) = s_c`,
`t(r + 1, c) = |t(r, c) - t(r, c + 1)|`. The leading terms `t(r, 0)` are 4, 2, 1, 1, 0, 1, ...

Conjecture (J. Vos Post, in the entry; the semiprime analog of Gilbreath's conjecture): the leading
term after the second row is always 0 or 1, i.e. `t(r, 0) ∈ {0, 1}` for all `r ≥ 2`. python3
(first 6000 semiprimes): true for `2 ≤ r < 6000`. This is not a case of Gilbreath's conjecture
for primes (`Gilbreath.gilbreath_conjecture` upstream).
-/

namespace OMA.S_oeis_a131749

/-- The `c`-th semiprime, `c ≥ 0` (`s 0 = 4`). -/
noncomputable def s (c : ℕ) : ℕ := Nat.nth (fun n => n.primeFactorsList.length = 2) c

/-- The table of successive absolute differences. -/
noncomputable def t : ℕ → ℕ → ℕ
  | 0, c => s c
  | r + 1, c => Int.natAbs ((t r c : ℤ) - t r (c + 1))

/-- The semiprime analog of Gilbreath's conjecture. -/
theorem main : ∀ r : ℕ, 2 ≤ r → t r 0 = 0 ∨ t r 0 = 1 := by
  sorry

end OMA.S_oeis_a131749
