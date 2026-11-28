import Mathlib

/-!
# A109860: Triangle whose n-th row contains the next n numbers relatively prime to n! and not occurring in a previous row. a(1) = 1.

Source: https://oeis.org/A109860
Credit: @Solfanbtc

Row 1 is `[1]`; for `n ≥ 2`, row `n` consists of the `n` least positive integers coprime to
`n!` that do not occur in an earlier row, taken in increasing order. (A number skipped because it
has a prime factor `≤ n` is never coprime to a later `m!`, so "the next `n` numbers" and "the `n`
least unused numbers" agree.) `upTo n` is the list of the terms of rows `1..n+1`, built one term at
a time by `step`. Checked with python: this reproduces every term of %S, %T, %U (`a(1..60)`).

Conjecture (Amarnath Murthy, in the entry): there are finitely many composite terms.
The entry also records its refutation: Franklin T. Adams-Watters (2006) notes that the sequence
contains infinitely many composites (through `n` rows there are about `n²/2` terms, while there
are only about `n²/(2 log n)` primes up to `(n+1)²`, and products of two nearby primes larger
than `n` get used). The conjecture is stated as written; it is expected to be false
(python: 336 composite terms in the first 60 rows, the largest being `12403 = 79 · 157`).
-/

namespace OMA.S_oeis_a109860

/-- Append the least positive integer coprime to `n!` not yet in `l`. -/
noncomputable def step (n : ℕ) (l : List ℕ) : List ℕ :=
  l ++ [sInf {m : ℕ | 0 < m ∧ Nat.Coprime m n.factorial ∧ m ∉ l}]

/-- The terms of rows `1, …, n + 1`. -/
noncomputable def upTo : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => (step (n + 2))^[n + 2] (upTo n)

/-- The terms of the sequence. -/
def terms : Set ℕ := {m | ∃ n, m ∈ upTo n}

/-- The conjecture as stated: only finitely many terms are composite. -/
theorem main : {m ∈ terms | 1 < m ∧ ¬ m.Prime}.Finite := by
  sorry

end OMA.S_oeis_a109860
