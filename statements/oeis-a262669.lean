import Mathlib

/-!
# A262669: Consider the Farey sequence of order n, Fn, and that the average distance between any two adjacent pairs in Fn is 1/A002088(n). Th

Source: https://oeis.org/A262669
Credit: @Solfanbtc

`F_n` is the Farey sequence of order `n` (fractions `a/b ∈ [0, 1]` with `1 ≤ b ≤ n`); it has
`A002088(n) = Σ_{m ≤ n} φ(m)` adjacent pairs, so the average gap is `1/A002088(n)`.

Reading of the entry. The name says A262669 counts adjacent pairs whose difference is *less*
than the average, but its data and Mathematica program (`Select[diff, ave < # &]`) count the
pairs whose difference is *greater* than the average; e.g. for `n = 5` the gaps are
1/5, 1/20, 1/12, 1/15, 1/10, 1/10, 1/15, 1/12, 1/20, 1/5 with average 1/10, and `a(5) = 2`
counts the two gaps 1/5. We follow the data: `G n` = number of gaps `> 1/A002088(n)`,
`E n` = number equal to it (A262670), `S n` = number below it.

Conjectures (OEIS A262669):
1. the sequence is monotonic (nondecreasing): `G n ≤ G (n+1)` for all `n ≥ 0` (the entry lists
   `n = 0, 1, 3, 4, 8, 12, 17, 23, 41, 59` as the cases of equality);
2. "twice A262669 plus A262670 never exceeds the number of the other pairs for n > 245":
   `2 G n + E n ≤ S n` for `n > 245`.
With the data's meaning of A262669 this second claim is consistent: python3 shows
`2 G + E > S` last happens at `n = 245` among `n ≤ 700` (with the name's literal meaning it would
fail for every large `n`). Python3 reproduces all listed terms of A262669 and A262670 and confirms
both claims for `n ≤ 700` (the equality cases being exactly the listed ones).
-/

namespace OMA.S_oeis_a262669

/-- The Farey sequence of order `n`, as a finite set of rationals. -/
def farey (n : ℕ) : Finset ℚ :=
  ((Finset.Icc 1 n).biUnion fun b => (Finset.range (b + 1)).image fun a : ℕ => (a : ℚ) / (b : ℚ))

/-- The number of adjacent pairs of `F_n` (A002088). -/
def numGaps (n : ℕ) : ℕ := ∑ m ∈ Finset.Icc 1 n, Nat.totient m

/-- Adjacent pairs `x < y` of `F_n` (no element of `F_n` strictly between). -/
def adjacent (n : ℕ) : Finset (ℚ × ℚ) :=
  (farey n ×ˢ farey n).filter fun p => p.1 < p.2 ∧ ∀ z ∈ farey n, ¬ (p.1 < z ∧ z < p.2)

/-- A262669 (as in its data): adjacent pairs whose gap exceeds the average. -/
def G (n : ℕ) : ℕ := ((adjacent n).filter fun p => 1 / (numGaps n : ℚ) < p.2 - p.1).card

/-- A262670: adjacent pairs whose gap equals the average. -/
def E (n : ℕ) : ℕ := ((adjacent n).filter fun p => p.2 - p.1 = 1 / (numGaps n : ℚ)).card

/-- Adjacent pairs whose gap is below the average. -/
def S (n : ℕ) : ℕ := ((adjacent n).filter fun p => p.2 - p.1 < 1 / (numGaps n : ℚ)).card

/-- The two conjectures of A262669. -/
theorem main : (∀ n : ℕ, G n ≤ G (n + 1)) ∧ (∀ n : ℕ, 245 < n → 2 * G n + E n ≤ S n) := by
  sorry

end OMA.S_oeis_a262669
