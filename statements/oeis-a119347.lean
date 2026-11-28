import Mathlib

/-!
# A119347: Number of distinct sums of distinct divisors of n. Here 0 (as the sum of an empty subset) is excluded from the count.

Source: https://oeis.org/A119347
Credit: @Solfanbtc

`a(n)` (offset 1) is the number of distinct values `∑_{d ∈ s} d` over the nonempty sets `s` of
divisors of `n`: 1, 3, 3, 7, 3, 12, ... (python3 reproduces the 76 listed terms).

The entry has two comments on the records of `a`:
* T. D. Noe (2010): "The records appear to occur at the highly abundant numbers, A002093,
  excluding 3 and 10";
* A. Eldar (2020): the indices of records occur at the highly abundant numbers, excluding 3 and
  10, if J. Coleman's conjecture at A002093 (all highly abundant numbers other than 3 and 10 are
  practical) is true.
`main` states Noe's (unconditional) conjecture: the record indices are exactly the highly
abundant numbers other than 3 and 10. It implies Eldar's conditional form. (The analogous
conditional statement for A030057 is `OMA.S_oeis_a030057.main`; it concerns a different
sequence.) python3: true for `n ≤ 6000` (records 1, 2, 4, 6, 8, 12, 16, 18, 20, 24, ...).

Conventions: a record index is `n ≥ 1` with `a(m) < a(n)` for all `1 ≤ m < n`; `n` is highly
abundant if `n ≥ 1` and `σ(m) < σ(n)` for all `1 ≤ m < n`.
-/

namespace OMA.S_oeis_a119347

open ArithmeticFunction

/-- A119347(n): the number of distinct sums of nonempty sets of divisors of `n`. -/
def a (n : ℕ) : ℕ :=
  ((n.divisors.powerset.filter fun s => s.Nonempty).image fun s => ∑ d ∈ s, d).card

/-- `n` is the index of a record of `a`. -/
def IsRecord (n : ℕ) : Prop := 1 ≤ n ∧ ∀ m, 1 ≤ m → m < n → a m < a n

/-- Highly abundant numbers (A002093). -/
def IsHighlyAbundant (n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ m, 1 ≤ m → m < n → ArithmeticFunction.sigma 1 m < ArithmeticFunction.sigma 1 n

/-- Noe's conjecture: the records of A119347 occur exactly at the highly abundant numbers other
than 3 and 10. -/
theorem main : {n | IsRecord n} = {n | IsHighlyAbundant n} \ {3, 10} := by
  sorry

end OMA.S_oeis_a119347
