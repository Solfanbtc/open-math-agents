import Mathlib

/-!
# A141116: Smallest n-digit prime with no identical adjacent digits (or 0 if no such prime exists).

Source: https://oeis.org/A141116
Credit: @Solfanbtc

`a(n)` (offset 1) is the least prime with exactly `n` decimal digits, no two adjacent digits
equal, or 0 if there is none: 2, 13, 101, 1013, 10103, ... (python3 reproduces the first seven
terms).

Conjecture (in the entry): `a(n) ≠ 0` for all `n`, i.e. for every `n ≥ 1` there is an `n`-digit
prime with no two equal adjacent digits (the entry reports this for `n ≤ 625`, using probable
primes).
-/

namespace OMA.S_oeis_a141116

/-- Conjecture: for every `n ≥ 1` some `n`-digit prime has no two identical adjacent digits. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = n ∧
    (Nat.digits 10 p).IsChain (· ≠ ·) := by
  sorry

end OMA.S_oeis_a141116
