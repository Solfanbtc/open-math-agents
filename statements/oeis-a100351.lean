import Mathlib

/-!
# A100351: Numbers n such that n-2^k is a semiprime for all k > 0 with 2^k < n.

Source: https://oeis.org/A100351
Credit: @Solfanbtc

A semiprime is a product of exactly two primes, not necessarily distinct
(`n.primeFactorsList.length = 2`). The known terms are `8, 4311` (no others below `5 · 10^10`,
Sean A. Irvine). The entry's program searches from `n = 3`: for `n ≤ 2` there is no `k > 0` with
`2^k < n`, so the condition would hold vacuously; we require `3 ≤ n` as the program does
(this does not affect finiteness). Checked with python: the set below has exactly the terms
`8, 4311` among `3 ≤ n < 200000`.

Conjecture (T. D. Noe, in the entry): this sequence is finite.
-/

namespace OMA.S_oeis_a100351

/-- `n` is a term: `n ≥ 3` and `n - 2^k` is a semiprime for every `k > 0` with `2^k < n`. -/
def IsTerm (n : ℕ) : Prop :=
  3 ≤ n ∧ ∀ k : ℕ, 0 < k → 2 ^ k < n → (n - 2 ^ k).primeFactorsList.length = 2

/-- The sequence A100351 is finite. -/
theorem main : {n : ℕ | IsTerm n}.Finite := by
  sorry

end OMA.S_oeis_a100351
