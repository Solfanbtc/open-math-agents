import Mathlib

/-!
# A109783: a(n) is the largest possible K such that there exists a K-digit in base n integer M such that for each N=1,2,...,K, the integer given by the first N digits of M in base n is divisible by N.

Source: https://oeis.org/A109783
Credit: @Solfanbtc

`M` is a `K`-digit number in base `n` when `n^(K-1) ≤ M < n^K`; its first `N` digits form
`M / n^(K-N)`. `M` is polydivisible when `N ∣ M / n^(K-N)` for `N = 1, …, K`. `a(n)` (`n ≥ 2`)
is the largest length `K` of a polydivisible number in base `n`, i.e. the supremum of
`{K | PolyLength n K}`. Checked with python (depth-first search over prefixes): this gives
`a(2..13) = 2, 6, 7, 10, 11, 18, 17, 22, 25, 26, 28, 35`, as in %S.

Conjectures (in the entry), both stated in `main`:
1. `a(n)` is finite for all `n > 1`: the lengths of polydivisible numbers in base `n` are bounded;
2. `a(n) ~ n · e`.
-/

namespace OMA.S_oeis_a109783

open Filter Topology

/-- There is a polydivisible `K`-digit number in base `n`. -/
def PolyLength (n K : ℕ) : Prop :=
  ∃ M : ℕ, n ^ (K - 1) ≤ M ∧ M < n ^ K ∧ ∀ N ∈ Finset.Icc 1 K, N ∣ M / n ^ (K - N)

/-- `a(n)`: the largest length of a polydivisible number in base `n`. -/
noncomputable def a (n : ℕ) : ℕ := sSup {K : ℕ | PolyLength n K}

/-- Polydivisible lengths are bounded in every base `n ≥ 2`, and `a(n) / (n e) → 1`. -/
theorem main : (∀ n : ℕ, 2 ≤ n → BddAbove {K : ℕ | PolyLength n K}) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / (n * Real.exp 1)) atTop (𝓝 1) := by
  sorry

end OMA.S_oeis_a109783
