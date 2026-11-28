import Mathlib

/-!
# A174979: Smallest prime p which is a concatenation of n^3 and the cubic digits 0, 1, 8.

Source: https://oeis.org/A174979
Credit: @Solfanbtc

Claim (entry comment): the sequence is infinite, i.e. a(n) exists for every n ≥ 1: for every n
some prime is a concatenation of n³ with cubic digits 0, 1, 8.

Reading of "concatenation" (as in the companion entry A174926: "n^2 embedded in otherwise only
square digits", and the examples 181 = 1//8//1, 1689211 = 1//68921//1, 1000081 = 1000//0//81):
the decimal string of the prime is u ++ (decimal digits of n³) ++ v, where u and v are strings over
{0, 1, 8}, u does not start with 0 (no leading zero), and u, v are not both empty. A python search
with this reading reproduces all 12 listed terms 11, 181, 127, 641, 11251, ..., 117281.
-/

namespace OMA.S_oeis_a174979

/-- Value of a decimal digit string, most significant digit first. -/
def val (l : List ℕ) : ℕ := Nat.ofDigits 10 l.reverse

/-- Decimal digits of m, most significant first. -/
def dec (m : ℕ) : List ℕ := (Nat.digits 10 m).reverse

/-- All digits are cubic digits 0, 1, 8. -/
def Cubic (l : List ℕ) : Prop := ∀ d ∈ l, d = 0 ∨ d = 1 ∨ d = 8

theorem main : ∀ n : ℕ, 1 ≤ n →
    ∃ u v : List ℕ, Cubic u ∧ Cubic v ∧ (u ≠ [] ∨ v ≠ []) ∧ u.head? ≠ some 0 ∧
      (val (u ++ dec (n ^ 3) ++ v)).Prime := by
  sorry

end OMA.S_oeis_a174979
