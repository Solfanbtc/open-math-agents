import Mathlib

/-!
# A155005: Smallest number having exactly n divisors that are contained in its decimal representation.

Source: https://oeis.org/A155005 (OEIS Foundation, CC BY-SA 4.0; conjecture by Robert G. Wilson v,
Jan 23 2009). Related: A121041(m), the number of divisors of m that are contained in the decimal
representation of m.
Credit: @Solfanbtc

Conjecture (OEIS): a(5+5n) = 1125*10^n for n > 0.

Formalization notes.
* A divisor d of m is "contained in the decimal representation" of m when the decimal string of
  d is a contiguous substring of that of m (example: a(5) = 120 with divisors 1, 2, 12, 20, 120).
  Nat.digits lists digits least significant first, and a string is a substring iff its reversal
  is a substring of the reversal, so this is `Nat.digits 10 d <:+: Nat.digits 10 m`.
* a(k) = 1125·10^n means 1125·10^n is the least positive m with exactly k such divisors, for
  k = 5 + 5n, n ≥ 1.
* Python (brute force over m ≤ 1.3·10^6) reproduces the first 17 terms, including
  a(10) = 11250 and a(15) = 112500. The data also lists a(20) = 1125000 and a(25) = 11250000.
-/

namespace OMA.S_oeis_a155005

/-- A121041(m): divisors of m whose decimal string occurs in that of m. -/
def containedDivisors (m : ℕ) : ℕ :=
  (m.divisors.filter fun d => Nat.digits 10 d <:+: Nat.digits 10 m).card

theorem main : ∀ n : ℕ, 1 ≤ n →
    IsLeast {m | 0 < m ∧ containedDivisors m = 5 + 5 * n} (1125 * 10 ^ n) := by
  sorry

end OMA.S_oeis_a155005
