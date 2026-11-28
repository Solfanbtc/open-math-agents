import Mathlib

/-!
# A329567: For all n >= 0, exactly seven sums are prime among a(n+i) + a(n+j), 0 <= i < j < 6: lexicographically earliest such sequence of di

Source: https://oeis.org/A329567
Credit: @Solfanbtc

A329567 is the lexicographically earliest sequence of distinct nonnegative integers such that for
every `n ≥ 0` exactly seven of the 15 sums `a(n+i) + a(n+j)`, `0 ≤ i < j < 6`, are prime (counted
with multiplicity). Data: 0, 1, 2, 3, 4, 8, 5, 11, 26, 15, 9, 32, ...

Model. `Valid s` says that `s : ℕ → ℕ` is injective and has the window property. The
lexicographically earliest valid sequence is built term by term: `a(n)` is the least value `v` such
that some valid sequence starts with `a(0), ..., a(n-1), v`. (Valid sequences exist — e.g. A329567
itself — and the window property and injectivity only involve finitely many terms at a time, so the
sequence obtained this way is itself valid and lexicographically least.) Python3: starting from
0, 1, 2, 3, 4, 8, the greedy continuation described in the entry reproduces all 89 listed terms.

Conjecture (OEIS A329567): the sequence is a permutation of the nonnegative integers. Injectivity
holds by construction; we state `Function.Bijective a`.
-/

namespace OMA.S_oeis_a329567

/-- The number of prime pairwise sums `s(n+i) + s(n+j)`, `0 ≤ i < j < 6`. -/
def primeSums (s : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((Finset.range 6 ×ˢ Finset.range 6).filter fun ij =>
    ij.1 < ij.2 ∧ (s (n + ij.1) + s (n + ij.2)).Prime).card

/-- `s` is a sequence of distinct nonnegative integers with exactly seven prime sums in every
window of six consecutive terms. -/
def Valid (s : ℕ → ℕ) : Prop := Function.Injective s ∧ ∀ n, primeSums s n = 7

/-- `pre n = [a(0), ..., a(n-1)]` for the lexicographically earliest valid sequence. -/
noncomputable def pre : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
      pre n ++ [sInf {v | ∃ s, Valid s ∧ (∀ i < n, s i = (pre n).getD i 0) ∧ s n = v}]

/-- A329567(n). -/
noncomputable def a (n : ℕ) : ℕ := (pre (n + 1)).getD n 0

/-- Conjecture: A329567 is a permutation of the nonnegative integers. -/
theorem main : Function.Bijective a := by
  sorry

end OMA.S_oeis_a329567
