import Mathlib

/-!
# A127441: Numbers n such that between n and n+sqrt(n) there are no primes.

Source: https://oeis.org/A127441
Credit: @Solfanbtc

`n` is a term if there is no prime `p` with `n < p ≤ n + √n`, i.e. `π(n + ⌊√n⌋) = π(n)`, as in the
PARI and Mathematica programs (`PrimePi` of a real number takes the floor). Data: 3, 7, 8, 13,
23, 24, 31, 113, 114, 115, 116.

Conjecture (C. W. Wu, Mar 08 2019, OEIS %C): most likely there are no further terms; any further
term exceeds 6787988999657777797. Stated as: the positive integers `n` with no prime in
`(n, n + ⌊√n⌋]` are exactly the 11 listed terms. (Wu's other remark, that under Oppermann's
conjecture all terms are nonsquares, is a conditional consequence and not a separate
conjecture.) Checked in Python for `n < 10^7`: exactly these 11.
-/

namespace OMA.S_oeis_a127441

/-- No prime in `(n, n + ⌊√n⌋]`. -/
def NoPrime (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → n < p → p ≤ n + Nat.sqrt n → False

theorem main : ∀ n : ℕ, 1 ≤ n →
    (NoPrime n ↔ n ∈ ({3, 7, 8, 13, 23, 24, 31, 113, 114, 115, 116} : Finset ℕ)) := by
  sorry

end OMA.S_oeis_a127441
