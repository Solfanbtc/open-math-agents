import Mathlib

/-!
# A158594: Numbers which yield a prime whenever a 3 is prefixed, appended or inserted.

Source: https://oeis.org/A158594 (OEIS Foundation, CC BY-SA 4.0).
Credit: @Solfanbtc

Conjecture (OEIS): "It is conjectured that sequences of this type are infinite; also that an
infinite number of primes is included." For this sequence: there are infinitely many terms, and
infinitely many of them are prime.

Formalization notes.
* For n ≥ 1 with decimal digits d_1 ... d_L (most significant first), inserting a 3 at position
  i (0 ≤ i ≤ L) gives the number with digits d_1 ... d_i 3 d_{i+1} ... d_L; i = 0 is prefixing
  and i = L is appending. n is a term iff all L + 1 such numbers are prime (example: 121 gives
  3121, 1321, 1231, 1213).
* Python: this definition gives exactly the 47 listed terms below 14300.
* The second claim implies the first; both are stated, as in the source.
-/

namespace OMA.S_oeis_a158594

/-- Digits of n, most significant first. -/
def digitsMSF (n : ℕ) : List ℕ := (Nat.digits 10 n).reverse

/-- The number obtained by inserting the digit 3 at position i (after the first i digits). -/
def insert3 (n i : ℕ) : ℕ :=
  let d := digitsMSF n
  Nat.ofDigits 10 (d.take i ++ [3] ++ d.drop i).reverse

/-- n is a term of A158594. -/
def IsTerm (n : ℕ) : Prop := 1 ≤ n ∧ ∀ i ≤ (digitsMSF n).length, (insert3 n i).Prime

theorem main : {n | IsTerm n}.Infinite ∧ {n | IsTerm n ∧ n.Prime}.Infinite := by
  sorry

end OMA.S_oeis_a158594
