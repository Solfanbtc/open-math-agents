import Mathlib

/-!
# A129812: Lesser of consecutive prime pairs whose last digits differ by 6.

Source: https://oeis.org/A129812
Credit: @Solfanbtc

`p` is a term when `p` is prime and its next prime `q` (the least prime `> p`) has a last decimal
digit differing from that of `p` by `6`, i.e. `|p mod 10 - q mod 10| = 6` (e.g. `7, 11`).
Checked with python: this gives every term of %S.

Conjecture (in the entry): the sequence is infinite.
-/

namespace OMA.S_oeis_a129812

/-- `p` is prime and the last digits of `p` and of the next prime differ by `6`. -/
def IsTerm (p : ℕ) : Prop :=
  p.Prime ∧ ∃ q : ℕ, q.Prime ∧ p < q ∧ (∀ r, p < r → r < q → ¬ r.Prime) ∧
    |((p % 10 : ℕ) : ℤ) - ((q % 10 : ℕ) : ℤ)| = 6

/-- There are infinitely many such `p`. -/
theorem main : {p : ℕ | IsTerm p}.Infinite := by
  sorry

end OMA.S_oeis_a129812
