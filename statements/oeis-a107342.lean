import Mathlib

/-!
# A107342: Semiprimes with semiprime digits (digits 4, 6, 9 only).

Source: https://oeis.org/A107342
Credit: @Solfanbtc

`n` is a term when `n` is a semiprime (exactly two prime factors counted with multiplicity,
A001358) and every decimal digit of `n` is a semiprime digit, i.e. one of 4, 6, 9.

Conjecture (Charles R Greathouse IV, Nov 12 2021): almost all terms (asymptotic density 1 within
the sequence) end with 9 and have either `3k+1` or `3k+2` occurrences of the digit 4, i.e.
the number of digits 4 is not divisible by 3. (Otherwise the term would be divisible by 2 or 3.)

Density 1 within the sequence: the proportion of terms `≤ N` with this property tends to 1
as `N → ∞`. (This also forces the sequence to be infinite: for a finite sequence the ratio is
eventually constant, and it is not 1 since the term 4 lacks the property.)
A python check reproduces %S, %T, %U; the proportion grows slowly (0.56 for terms below 10^7).
-/

namespace OMA.S_oeis_a107342

open Filter Topology

/-- `n` is in A107342: a semiprime all of whose decimal digits are 4, 6 or 9. -/
abbrev IsTerm (n : ℕ) : Prop :=
  n.primeFactorsList.length = 2 ∧ ∀ d ∈ Nat.digits 10 n, d = 4 ∨ d = 6 ∨ d = 9

/-- The property conjectured for almost all terms: last digit 9, and the number of digits 4 is
not a multiple of 3. -/
abbrev Good (n : ℕ) : Prop :=
  n % 10 = 9 ∧ (Nat.digits 10 n).count 4 % 3 ≠ 0

/-- Conjecture: the terms with property `Good` have asymptotic density 1 within A107342. -/
theorem main : Tendsto (fun N : ℕ =>
      (((Finset.range (N + 1)).filter fun n => IsTerm n ∧ Good n).card : ℝ) /
        ((Finset.range (N + 1)).filter IsTerm).card) atTop (𝓝 1) := by
  sorry

end OMA.S_oeis_a107342
