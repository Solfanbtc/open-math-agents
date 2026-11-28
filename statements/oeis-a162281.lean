import Mathlib

/-!
# A162281: Values of sigma_0(n) for n in A162279.

Source: https://oeis.org/A162281
Credit: @Solfanbtc

A162279 lists the numbers `n` for which some `m > n` has `σ(m) = σ(n)` and `σ₀(m) = σ₀(n)`
(and no `m < n` does), and A162281 lists the values `σ₀(n)` for those `n`. The set of values
occurring in A162281 is therefore the set of `σ₀(n)` over all `n` for which another number `m ≠ n`
has the same `σ` and the same `σ₀` (the minimal member of each such class has the same `σ₀`).
Example: `σ(14) = σ(15) = 24` and `σ₀(14) = σ₀(15) = 4`.
The entry shows no prime can appear.

Conjecture (M. Alekseyev, OEIS A162281): every composite number appears in this sequence, i.e. for
every composite `c` there are distinct positive integers `n ≠ m` with `σ₀(n) = σ₀(m) = c` and
`σ(n) = σ(m)`.
-/

namespace OMA.S_oeis_a162281

open ArithmeticFunction

/-- Alekseyev's conjecture. -/
theorem main : ∀ c : ℕ, 1 < c → ¬ c.Prime →
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ n ≠ m ∧ sigma 0 n = c ∧ sigma 0 m = c ∧ sigma 1 n = sigma 1 m := by
  sorry

end OMA.S_oeis_a162281
