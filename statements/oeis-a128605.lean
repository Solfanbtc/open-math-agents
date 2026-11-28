import Mathlib

/-!
# A128605: Smallest number m having exactly n divisors d with sqrt(m/2) <= d < sqrt(2*m).

Source: https://oeis.org/A128605
Credit: @Solfanbtc

`mid(m)` (A067742) is the number of divisors `d` of `m` with `sqrt(m/2) ≤ d < sqrt(2m)`, i.e.
`m ≤ 2d^2` and `d^2 < 2m`; `a(n)` (offset 0) is the least `m ≥ 1` with `mid(m) = n`:
3, 1, 6, 72, 120, 1800, 840, ...

A240542(k) is the alternating sum of row `k` of A235791, the triangle in which column `j` lists
`j` copies of each positive integer starting in row `j(j+1)/2`, so `A235791(k, j) =
⌊(k - j(j+1)/2)/j⌋ + 1` for `j(j+1)/2 ≤ k`; A240542(k) is the diagonal coordinate of the midpoint
of the Dyck path `p(k)` of A237593 (symmetric representation of `σ(k)`), so the gap on the
diagonal between `p(k)` and `p(k-1)` is `A240542(k) - A240542(k-1)` (with A240542(0) = 0).

Conjecture (H. F. W. Hoft, 2017, in the entry): `a(n)` is the first `k` for which the paths
`p(k)` and `p(k-1)` have a gap of exactly `n` units on the diagonal. (This would follow from the
conjecture of A240542 that these gaps equal `mid(k)`.) python3: both first-occurrence maps agree,
and the gaps equal `mid(k)`, for `k ≤ 300000`.
-/

namespace OMA.S_oeis_a128605

/-- A067742: the number of middle divisors of `m`. -/
def mid (m : ℕ) : ℕ := (m.divisors.filter fun d => m ≤ 2 * d ^ 2 ∧ d ^ 2 < 2 * m).card

/-- A128605(n): the least `m ≥ 1` with exactly `n` middle divisors. -/
noncomputable def a (n : ℕ) : ℕ := sInf {m : ℕ | 1 ≤ m ∧ mid m = n}

/-- A240542(k) = ∑_{j ≥ 1, j(j+1)/2 ≤ k} (-1)^(j+1) A235791(k, j). -/
def A240542 (k : ℕ) : ℤ :=
  ∑ j ∈ (Finset.Icc 1 k).filter (fun j => j * (j + 1) / 2 ≤ k),
    (-1) ^ (j + 1) * (((k - j * (j + 1) / 2) / j + 1 : ℕ) : ℤ)

/-- The gap on the diagonal between the Dyck paths `p(k)` and `p(k-1)`. -/
def gap (k : ℕ) : ℤ := A240542 k - A240542 (k - 1)

/-- Hoft's conjecture: `a(n)` is the first `k ≥ 1` with a diagonal gap of exactly `n`. -/
theorem main : ∀ n : ℕ, a n = sInf {k : ℕ | 1 ≤ k ∧ gap k = n} := by
  sorry

end OMA.S_oeis_a128605
