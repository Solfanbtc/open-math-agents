import Mathlib

/-!
# A336701: Numbers k for which A000265(1+A000265(sigma(k))) is equal to A000265(1+k).

Source: https://oeis.org/A336701
Credit: @Solfanbtc

Claim (entry comment, Antti Karttunen, Aug 2020): there are no even terms, i.e. no even k ≥ 1
with A000265(1 + A000265(σ(k))) = A000265(1 + k). (The entry notes this is equivalent to there
being no k with A336698(k) = 1 + k.)

Conventions: A000265(n) is the odd part of n, n / 2^v₂(n); σ = `ArithmeticFunction.sigma 1`.
Terms are positive integers (offset 1), so k ≥ 1; k = 0 is excluded (with σ(0) = 0 in Mathlib it
would satisfy the equation trivially). A python check gives exactly the listed terms
1, 3, 7, 15, 31, 127, 1023, 8191, 34335, 57855, 131071, 524287 below 2·10^6, all odd.
-/

namespace OMA.S_oeis_a336701

/-- A000265: the odd part of n. -/
def oddPart (n : ℕ) : ℕ := n / 2 ^ padicValNat 2 n

/-- k is a term of A336701. -/
def IsTerm (k : ℕ) : Prop :=
  oddPart (1 + oddPart (ArithmeticFunction.sigma 1 k)) = oddPart (1 + k)

theorem main : ∀ k : ℕ, 0 < k → Even k → ¬ IsTerm k := by
  sorry

end OMA.S_oeis_a336701
