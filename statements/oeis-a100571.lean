import Mathlib

/-!
# A100571: Cubes m^3 such that m^3 is the sum of m-1 consecutive primes plus a larger prime.

Source: https://oeis.org/A100571
Credit: @Solfanbtc

`m^3` is a term if `m^3 = p_{t+1} + … + p_{t+m-1} + q` for some run of `m - 1` consecutive primes
and a prime `q` larger than all of them (`q > p_{t+m-1}`), as in Robert Israel's corrected
definition and Maple program. Here `Nat.nth Nat.Prime i` is the `(i+1)`-th prime (`2` for `i = 0`),
and `m ≥ 2` (the cubes `> 1`). Examples: `27 = 3 + 5 + 19`, `64 = 5 + 7 + 11 + 41`.

Conjecture (Giovanni Teofilatto, in the entry): the sequence consists of all cubes `> 1` except
`8^3 = 512`, i.e. for `m ≥ 2`, `m^3` is a term iff `m ≠ 8`. Checked with python: for
`2 ≤ m < 300` the only `m` that fails is `8`, and %S, %T, %U (all cubes `2^3..40^3` but `8^3`)
agree.
-/

namespace OMA.S_oeis_a100571

/-- `m^3` is the sum of `m - 1` consecutive primes plus a prime larger than them. -/
def IsTerm (m : ℕ) : Prop :=
  ∃ t q : ℕ, q.Prime ∧ Nat.nth Nat.Prime (t + m - 2) < q ∧
    m ^ 3 = (∑ i ∈ Finset.range (m - 1), Nat.nth Nat.Prime (t + i)) + q

/-- For `m ≥ 2`, `m^3` belongs to A100571 exactly when `m ≠ 8`. -/
theorem main : ∀ m : ℕ, 2 ≤ m → (IsTerm m ↔ m ≠ 8) := by
  sorry

end OMA.S_oeis_a100571
