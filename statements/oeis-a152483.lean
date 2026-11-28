import Mathlib

/-!
# A152483: Even numbers which are not the sum of 2 odd semiprimes.

Source: https://oeis.org/A152483
Credit: @Solfanbtc

Claim (entry comment): the sequence is complete as listed ("No more terms < 10^9. Conjectured to be
complete."), i.e. the positive even numbers that are not a sum of two odd semiprimes are exactly
2, 4, 6, 8, 10, 12, 14, 16, 20, 22, 26, 28, 32, 38, 52, 62.

Conventions: a semiprime is a product of two primes, not necessarily distinct (Ω(n) = 2, i.e.
`n.primeFactorsList.length = 2`); the two summands may be equal (e.g. 18 = 9 + 9). Terms are
positive even numbers (offset 1, first term 2). A python check with these conventions finds
exactly the 16 listed numbers among the even numbers up to 2·10^5. The entry's example: 64 = 9 + 55.
-/

namespace OMA.S_oeis_a152483

/-- Odd semiprime. -/
def OddSemiprime (n : ℕ) : Prop := Odd n ∧ n.primeFactorsList.length = 2

theorem main : ∀ e : ℕ, 0 < e → Even e →
    ((¬ ∃ s t : ℕ, OddSemiprime s ∧ OddSemiprime t ∧ s + t = e) ↔
      e ∈ ({2, 4, 6, 8, 10, 12, 14, 16, 20, 22, 26, 28, 32, 38, 52, 62} : Finset ℕ)) := by
  sorry

end OMA.S_oeis_a152483
