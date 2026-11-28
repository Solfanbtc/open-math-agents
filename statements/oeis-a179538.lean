import Mathlib

/-!
# A179538: Numbers 2n+1 for which A003558(n), n>=1, are record values of A003558.

Source: https://oeis.org/A179538
Credit: @Solfanbtc

A003558(n) is the multiplicative suborder of 2 mod `2n+1`: the least `m > 0` with
`2^m ≡ ±1 (mod 2n+1)`. A179538 lists the numbers `2n+1` (`n ≥ 1`) at which A003558 attains a record
(a value larger than at all `1 ≤ n' < n`): 3, 5, 7, 11, 13, 19, 23, 29, 37, ..., 107, 121, 131, ...

Conjecture (V. Shevelev, OEIS A179538): all terms are primes except for a finite set of squares of
primes (J. W. Layman: among the first 5000 terms only `a(21) = 121 = 11^2` is not prime). We state:
the composite terms form a finite set, and each of them is the square of a prime.
Python3: the 22 listed terms are reproduced, and among the 6362 records with `2n+1 < 1.2·10^5`
the only non-prime is 121.
-/

namespace OMA.S_oeis_a179538

/-- A003558(n): the least `m > 0` with `2^m ≡ ±1 (mod 2n+1)`. -/
noncomputable def sord (n : ℕ) : ℕ :=
  sInf {m | 0 < m ∧ (2 ^ m % (2 * n + 1) = 1 ∨ 2 ^ m % (2 * n + 1) = 2 * n)}

/-- `b` is a term of A179538. -/
def IsTerm (b : ℕ) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ b = 2 * n + 1 ∧ ∀ m : ℕ, 1 ≤ m → m < n → sord m < sord n

/-- Shevelev's conjecture. -/
theorem main :
    {b | IsTerm b ∧ ¬ b.Prime}.Finite ∧ ∀ b, IsTerm b → ¬ b.Prime → ∃ p : ℕ, p.Prime ∧ b = p ^ 2 := by
  sorry

end OMA.S_oeis_a179538
