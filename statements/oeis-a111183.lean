import Mathlib

/-!
# A111183: a(n) = prime(x) - pi(x) where x is the least x such that (prime(x+1) - pi(x+1)) - (prime(x) - pi(x)) = n.

Source: https://oeis.org/A111183
Credit: @Solfanbtc

Let `g(x) = prime(x) - π(x)` for `x ≥ 1`, with `prime(1) = 2` (1-indexed, as in the PARI
program) and `π` the prime-counting function. `a(n) = g(x)` for the least `x ≥ 1` with
`g(x+1) - g(x) = n`.

Conjecture (Cino Hilliard, OEIS %C): `a(n)` exists for every `n ≥ 1`. That is, for every
`n ≥ 1` there is an `x ≥ 1` with `g(x+1) - g(x) = n`. Recomputed in Python: the least
witnesses give `a(1..20)` exactly as in the data. Note `g(x+1) - g(x) = (prime(x+1) - prime(x))
- [x+1 is prime]`.
-/

namespace OMA.S_oeis_a111183

/-- `g(x) = prime(x) - π(x)`, with `prime(x) = Nat.nth Nat.Prime (x - 1)` for `x ≥ 1`. -/
noncomputable def g (x : ℕ) : ℤ := (Nat.nth Nat.Prime (x - 1) : ℤ) - (Nat.primeCounting x : ℤ)

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ x : ℕ, 1 ≤ x ∧ g (x + 1) - g x = n := by
  sorry

end OMA.S_oeis_a111183
