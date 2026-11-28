import Mathlib

/-!
# A346298: a(n) is the smallest nonnegative number not in a(0..n-1) such that the sequence a(0..n) forms the starting row of an XOR-triangle

Source: https://oeis.org/A346298
Credit: @Solfanbtc

The XOR-triangle of a finite list `L` has rows `row 0 = L` and
`row (k+1) = [x_0 xor x_1, x_1 xor x_2, ...]` where `row k = [x_0, x_1, ...]`. `a(n)` (offset 0)
is the smallest nonnegative integer not among `a(0), ..., a(n-1)` such that every row of the
XOR-triangle of `[a(0), ..., a(n)]` has distinct values. Data: 0, 1, 2, 4, 3, 7, 5, 8, 16, 6, ...
(A suitable value always exists: a value with a new highest bit adds one entry to each row, and
these new entries all have that bit while the old ones do not; so the `sInf` below is the least
element of a nonempty set.)

Conjecture (OEIS A346298): the sequence is a permutation of the nonnegative integers.
Injectivity holds by construction; the content is surjectivity. We state `Function.Bijective a`.
Checked by `#eval` of a computable mirror of this definition (bounded search, rows up to the
list length): it gives the first 40 listed terms.
-/

namespace OMA.S_oeis_a346298

/-- The next row of an XOR-triangle. -/
def nextRow (L : List ℕ) : List ℕ := List.zipWith (· ^^^ ·) L L.tail

/-- Every row of the XOR-triangle of `L` has distinct entries. -/
def Good (L : List ℕ) : Prop := ∀ k : ℕ, (nextRow^[k] L).Nodup

/-- `pre n = [a(0), ..., a(n-1)]`. -/
noncomputable def pre : ℕ → List ℕ
  | 0 => []
  | n + 1 => pre n ++ [sInf {v | v ∉ pre n ∧ Good (pre n ++ [v])}]

/-- A346298(n). -/
noncomputable def a (n : ℕ) : ℕ := (pre (n + 1)).getLast?.getD 0

/-- Conjecture: A346298 is a permutation of the nonnegative integers. -/
theorem main : Function.Bijective a := by
  sorry

end OMA.S_oeis_a346298
