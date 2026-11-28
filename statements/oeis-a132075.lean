import Mathlib

/-!
# A132075: A conjectured permutation of the positive integers such that for every n, a(n) is the largest number among a(1), a(2), ..., a(n) that when added to a(n+1) gives a prime.

Source: https://oeis.org/A132075
Credit: @Solfanbtc

Row `r ≥ 1` of A088643 starts with `r`; each next term is the largest `m < r`, `m ≥ 1`, not yet in
the row with `m +` (previous term) prime; the row stops when there is none (same encoding as
`OMA.S_oeis_a088643`). The entry's construction of A132075: write the rows backwards and keep
only the first quarter of each (`trunc r` = the first `⌊len/4⌋` terms of the reversed row
`r`: `[], [], [], [1], ..., [1, 2], ..., [1, 4, 3], ...`); start from `1, 2, 3` and repeatedly
replace the current list by the first truncated row that properly extends it. (Taking the least
such `r` each time is the same as continuing the scan from the previous choice.) python3 (rows up
to 2600, all of them permutations): this reproduces the 26 listed terms and gives 650 terms.

Conjectures (in the entry): (1) the sequence is infinite, i.e. there is always a truncated row
extending the current list; (2) it is the unique sequence containing infinitely many complete
rows of A088643 (read backwards, as initial segments, the sense in which its terms come from the
rows); (3) for every `n > 0` there is `N` such that the first `n` terms are (in this sense)
contained in every row from the `N`-th onwards, i.e. the reversed rows converge to the sequence
(cf. the comments of M. F. Hasler and P. Munn). python3: for `n ≤ 100`, every reversed row `r`
with `500 < r ≤ 2600` begins with the first `n` terms.
-/

namespace OMA.S_oeis_a132075

/-- The largest `m < n`, `m ≥ 1`, not in `r`, with `m + last r` prime. -/
def next (n : ℕ) (r : List ℕ) : Option ℕ :=
  ((List.range n).reverse.filter fun m =>
    decide (1 ≤ m ∧ m ∉ r ∧ (m + r.getLast!).Prime)).head?

/-- Extend the row `r` by at most `fuel` greedy steps. -/
def build (n : ℕ) : ℕ → List ℕ → List ℕ
  | 0, r => r
  | fuel + 1, r =>
    match next n r with
    | none => r
    | some m => build n fuel (r ++ [m])

/-- Row `n` of A088643. -/
def row (n : ℕ) : List ℕ := build n n [n]

/-- The first quarter of the reversed row `r`. -/
def trunc (r : ℕ) : List ℕ := (row r).reverse.take ((row r).length / 4)

/-- `trunc r` properly extends the list `S`. -/
def Extends (S : List ℕ) (r : ℕ) : Prop := S <+: trunc r ∧ S.length < (trunc r).length

/-- The successive lists chosen by the construction. -/
noncomputable def chosen : ℕ → List ℕ
  | 0 => [1, 2, 3]
  | k + 1 => trunc (sInf {r : ℕ | 1 ≤ r ∧ Extends (chosen k) r})

/-- A132075(n), `n ≥ 1` (meaningful when the construction does not stop). -/
noncomputable def a (n : ℕ) : ℕ := (chosen n).getD (n - 1) 0

/-- The reversed row `r` is an initial segment of the sequence `b` (offset 1). -/
def RowIn (b : ℕ → ℕ) (r : ℕ) : Prop :=
  ∀ i < (row r).length, b (i + 1) = (row r).reverse.getD i 0

/-- The three conjectures of the entry. -/
theorem main :
    (∀ k : ℕ, ∃ r : ℕ, 1 ≤ r ∧ Extends (chosen k) r) ∧
    ({r : ℕ | 1 ≤ r ∧ RowIn a r}.Infinite ∧
      ∀ b : ℕ → ℕ, {r : ℕ | 1 ≤ r ∧ RowIn b r}.Infinite → ∀ n : ℕ, 1 ≤ n → b n = a n) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ N : ℕ, ∀ r : ℕ, N ≤ r → ∀ i < n,
      (row r).reverse.getD i 0 = a (i + 1)) := by
  sorry

end OMA.S_oeis_a132075
