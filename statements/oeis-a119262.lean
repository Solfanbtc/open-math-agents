import Mathlib

/-!
# A119262: Number of B-trees of order infinity with n leaves, where a(n) = Sum_{k=1..floor(n/2)} a(k)*C(n-k-1,n-2*k) for n >= 2, with a(0)=0,

Source: https://oeis.org/A119262
Credit: @Solfanbtc

`a` is given by its defining recurrence: `a(0) = 0`, `a(1) = 1`, and
`a(n) = Σ_{k=1}^{⌊n/2⌋} a(k) C(n-k-1, n-2k)` for `n ≥ 2` (`IsA`, which determines `a`; `main`
quantifies over every such `a`).

The Young–Fibonacci lattice: its elements are the words over `{1, 2}` (lists with entries `1` or
`2`), and `w` covers `v` when `v` is obtained from `w` by changing a `2` that has only `2`s to its
left into a `1`, or by deleting the leftmost `1` of `w` when it has only `2`s to its left; the order
is the reflexive-transitive closure. (Checked with python: with this rule the poset is
1-differential, as the Young–Fibonacci lattice is.) A lower set is a finite set of words closed
under going down.

Conjectures (in the entry), both stated in `main`:
1. (Ludovic Schwob, 2026, tested up to `n = 28`) for `n ≥ 1`, `a(n)` is the number of lower sets
   of size `n - 1` in the Young–Fibonacci lattice;
2. (Benedict W. J. Irwin, 2017) with `M_n` the `n × n` matrix (`1 ≤ i, j ≤ n`) with entries
   `0` for `i < j - 1`, `-1` for `i = j - 1`, and `C(i - j, n - i)` otherwise, `a(n+1) = det M_n`
   (`n ≥ 1`; indices are shifted to `Fin n` below).
Checked with python: 1 for `n ≤ 12` and 2 for `n ≤ 14`, against %S.
-/

namespace OMA.S_oeis_a119262

/-- The defining recurrence of A119262. -/
def IsA (a : ℕ → ℤ) : Prop :=
  a 0 = 0 ∧ a 1 = 1 ∧ ∀ n : ℕ, 2 ≤ n →
    a n = ∑ k ∈ Finset.Icc 1 (n / 2), a k * ((n - k - 1).choose (n - 2 * k) : ℤ)

/-- Words over `{1, 2}`. -/
def IsWord (w : List ℕ) : Prop := ∀ x ∈ w, x = 1 ∨ x = 2

/-- `w` covers `v` in the Young–Fibonacci lattice. -/
def Covers (w v : List ℕ) : Prop :=
  ∃ k : ℕ, k < w.length ∧ (∀ i < k, w.getD i 0 = 2) ∧
    ((w.getD k 0 = 2 ∧ v = w.set k 1) ∨ (w.getD k 0 = 1 ∧ v = w.eraseIdx k))

/-- The Young–Fibonacci order: `v ≤ w`. -/
def YFle (v w : List ℕ) : Prop := Relation.ReflTransGen (fun x y => Covers y x) v w

/-- `S` is a (finite) lower set of the Young–Fibonacci lattice. -/
def IsLowerSet (S : Finset (List ℕ)) : Prop :=
  (∀ w ∈ S, IsWord w) ∧ ∀ w ∈ S, ∀ v, YFle v w → v ∈ S

/-- Irwin's matrix `M_n`, with indices shifted to `Fin n`. -/
def M (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if (i : ℕ) + 1 < j then 0
    else if (i : ℕ) + 1 = j then -1
    else (((i : ℕ) - j).choose (n - ((i : ℕ) + 1)) : ℤ)

/-- Schwob's and Irwin's conjectures for A119262. -/
theorem main : ∀ a : ℕ → ℤ, IsA a →
    (∀ n : ℕ, 1 ≤ n → a n = {S : Finset (List ℕ) | IsLowerSet S ∧ S.card = n - 1}.ncard) ∧
    (∀ n : ℕ, 1 ≤ n → a (n + 1) = (M n).det) := by
  sorry

end OMA.S_oeis_a119262
