import Mathlib

/-!
# A099468: Numbers n such that there are no primes < 2n in the sequence m(0)=n, m(k+1)=m(k)+4k.

Source: https://oeis.org/A099468
Credit: @Solfanbtc

The sequence `m(0) = n`, `m(k+1) = m(k) + 4k` is `m(k) = n + 2k(k-1)`. Here `n` is in A099468
when no term `m(k) < 2n` is prime.

Restriction to odd `n` (minimal fix): taken literally, the definition holds for every even
`n ≥ 4`, since then every `m(k)` is even and at least 4. The data and the Mathematica program
of the entry only consider odd `n` (`Do[..., {m, 1, 10000, 2}]`), so odd `n` is the intended
reading.

Conjecture (T. D. Noe, comment: no others below `10^8`, conjectured to be complete): the odd
`n` with this property are exactly the 18 listed terms
`1, 21, 45, 51, 81, 213, 249, 315, 477, 525, 681, 891, 1143, 1221, 1851, 1965, 2415, 5133`.
A python check up to `2 * 10^5` gives exactly these terms.
-/

namespace OMA.S_oeis_a099468

/-- `n` is in A099468: no term `n + 2k(k-1) < 2n` of the sequence is prime (for odd `n`). -/
def IsTerm (n : ℕ) : Prop :=
  Odd n ∧ ∀ k : ℕ, n + 2 * k * (k - 1) < 2 * n → ¬ (n + 2 * k * (k - 1)).Prime

/-- Conjecture: A099468 is complete, with exactly the listed 18 terms. -/
theorem main : {n : ℕ | IsTerm n} =
    {1, 21, 45, 51, 81, 213, 249, 315, 477, 525, 681, 891, 1143, 1221, 1851, 1965, 2415,
      5133} := by
  sorry

end OMA.S_oeis_a099468
