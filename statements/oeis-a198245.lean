import Mathlib

/-!
# A198245: Euler primes: Primes p that divide E(p - 3), where E(k) is the k-th Euler number.

Source: https://oeis.org/A198245 (OEIS Foundation, CC BY-SA 4.0). Reference: R. Meštrović,
"On Euler primes" (2012), as cited in the entry: "Mestrovic (2012) computes that only three
primes < 10^7 are in the sequence, but he conjectures that the sequence is infinite."
Credit: @Solfanbtc

Conjecture (OEIS, Meštrović): there are infinitely many primes p dividing E(p - 3).

Formalization notes.
* E(k) are the Euler numbers 1, 0, -1, 0, 5, 0, -61, ... (e.g.f. sech x; even-indexed values
  A028296, odd-indexed values 0, as the entry says), defined by E(odd) = 0, E(0) = 1 and
  Σ_{i=0..m} C(2m, 2i) E(2i) = 0 for m ≥ 1. Divisibility by p does not depend on the sign
  convention.
* For p = 2, 3 the natural-number subtraction gives E(0) = 1, which no prime divides, so these
  small cases are not terms, as in the data.
* A python computation with this definition finds exactly 149 and 241 among primes < 258.
-/

namespace OMA.S_oeis_a198245

/-- `eulerEven m` = E(2m): E(0) = 1 and E(2m) = -Σ_{i<m} C(2m, 2i) E(2i) for m ≥ 1. -/
def eulerEven : ℕ → ℤ
  | 0 => 1
  | m + 1 => -∑ i : Fin (m + 1), ((2 * (m + 1)).choose (2 * i.val) : ℤ) * eulerEven i.val

/-- The k-th Euler number E(k). -/
def eulerNumber (k : ℕ) : ℤ := if k % 2 = 1 then 0 else eulerEven (k / 2)

theorem main : {p : ℕ | p.Prime ∧ (p : ℤ) ∣ eulerNumber (p - 3)}.Infinite := by
  sorry

end OMA.S_oeis_a198245
