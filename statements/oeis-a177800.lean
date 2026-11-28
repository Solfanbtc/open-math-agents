import Mathlib

/-!
# A177800: The maximal length of the chain of consecutive primes starting with A177798(n) such that all of them are odious.

Source: https://oeis.org/A177800
Credit: @Solfanbtc

Claim (entry comment, Vladimir Shevelev): over the primes, the length of a chain of consecutive
odious primes is not bounded (in contrast to all positive integers, where runs of consecutive
odious numbers have length at most 2).

Conventions: n is odious when its binary expansion has an odd number of 1's (A000069). Consecutive
primes are p_k, p_(k+1), ..., p_(k+L-1) in the list of all primes (`Nat.nth Nat.Prime`). The claim
is: for every L there is a run of L consecutive primes that are all odious. A python check finds a
run of length 25 among the primes below 10^7.
-/

namespace OMA.S_oeis_a177800

/-- n is odious: odd binary weight. -/
def Odious (n : ℕ) : Prop := Odd (Nat.digits 2 n).sum

theorem main : ∀ L : ℕ, ∃ k : ℕ, ∀ j < L, Odious (Nat.nth Nat.Prime (k + j)) := by
  sorry

end OMA.S_oeis_a177800
