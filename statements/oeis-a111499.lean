import Mathlib

/-!
# A111499: a(n) = floor(10^n/PrimePi(10^n)) - 1.

Source: https://oeis.org/A111499
Credit: @Solfanbtc

`a(n) = ⌊10^n / π(10^n)⌋ - 1` (`n ≥ 1`), with `π = Nat.primeCounting` (so natural-number
division is the floor). Checked with python: this gives `a(1..10)` of %S from the known values of
`π(10^n)`, and the successive differences of all listed terms from `a(3)` on are `2` or `3`.

Conjecture (Cino Hilliard, in the entry): except for the first 2 terms, the difference between
successive terms is 2 or 3, i.e. `a(n+1) - a(n) ∈ {2, 3}` for `n ≥ 3` (`a(3) - a(2) = 1`).
Heuristically `10^n / π(10^n) = n log 10 - 1 + o(1)` grows by `log 10 = 2.3026…` per step, and the
entry points to Pierre Dusart's explicit bounds for `π(x)` (Ramanujan J. 45 (2018)), with which
Giovanni Resta computed the terms up to `n = 10000`.
-/

namespace OMA.S_oeis_a111499

/-- A111499. -/
def a (n : ℕ) : ℕ := 10 ^ n / Nat.primeCounting (10 ^ n) - 1

/-- From `a(3)` on, successive differences are `2` or `3`. -/
theorem main : ∀ n : ℕ, 3 ≤ n → a (n + 1) = a n + 2 ∨ a (n + 1) = a n + 3 := by
  sorry

end OMA.S_oeis_a111499
