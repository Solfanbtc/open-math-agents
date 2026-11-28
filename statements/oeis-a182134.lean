import Mathlib

/-!
# A182134: Number of primes p such that prime(n) < p < prime(n)^(1 + 1/n).

Source: https://oeis.org/A182134
Credit: @Solfanbtc

`a(n)` (offset 1) is the number of primes `p` with `prime(n) < p < prime(n)^(1 + 1/n)`, where
`prime(n)` is the n-th prime (`prime(1) = 2`, i.e. `Nat.nth Nat.Prime (n - 1)`) and the power is
the real power.

Conjecture (F. Firoozbakht, Oct 18 2014, OEIS A182134): `a(n) = 1` only for
`n = 1, 2, 3, 4, 8`. We state that `{n ≥ 1 | a(n) = 1} = {1, 2, 3, 4, 8}` (that these five
indices do have `a(n) = 1` is part of the data).
The entry's other conjectures are stated elsewhere or settled: positivity of all terms is
Firoozbakht's conjecture (`Firoozbakht.firoozbakht_conjecture` upstream, `oeis-a182519`), and
unboundedness is reported proved via Maier's theorem. The present claim is not implied by those:
it requires two primes in the interval.

Checked with python3: the definition reproduces the 105 listed terms, and `a(n) = 1` holds
exactly for `n ∈ {1, 2, 3, 4, 8}` among `n < 1.5·10^6`.
-/

namespace OMA.S_oeis_a182134

/-- The `n`-th prime, `prime 1 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A182134(n): the number of primes strictly between `prime(n)` and `prime(n)^(1 + 1/n)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  {p : ℕ | p.Prime ∧ prime n < p ∧ (p : ℝ) < (prime n : ℝ) ^ (1 + 1 / (n : ℝ))}.ncard

/-- Firoozbakht's conjecture: `a(n) = 1` exactly for `n = 1, 2, 3, 4, 8`. -/
theorem main : {n : ℕ | 1 ≤ n ∧ a n = 1} = {1, 2, 3, 4, 8} := by
  sorry

end OMA.S_oeis_a182134
