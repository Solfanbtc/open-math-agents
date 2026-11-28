import Mathlib

/-!
# A121878: a(1)=1. a(n) = the smallest positive integer not occurring earlier in the sequence such that a(n-1)+a(n) is squarefree.

Source: https://oeis.org/A121878
Credit: @Solfanbtc

`a(1) = 1`, and `a(n)` is the least positive integer not among `a(1), ..., a(n-1)` with
`a(n-1) + a(n)` squarefree (such a number exists, as there are infinitely many squarefree
numbers; `sInf` below picks the least one). Data: 1, 2, 3, 4, 6, 5, 8, 7, 10, 9, ...
python3 reproduces the 72 listed terms; after 20001 terms, every number up to 20000 has
occurred.

Conjecture (D. Orr, 2015, in the entry): the sequence is a permutation of the natural numbers.
By construction no number repeats, so this says that every positive integer occurs.
-/

namespace OMA.S_oeis_a121878

/-- `terms k = [a(1), ..., a(k+1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 =>
    let l := terms k
    l ++ [sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ Squarefree (l.getLastD 0 + m)}]

/-- A121878(n), `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

/-- Conjecture: every positive integer occurs in A121878. -/
theorem main : ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a121878
