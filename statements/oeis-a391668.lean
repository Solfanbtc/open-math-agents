import Mathlib

/-!
# A391668: Table read by antidiagonals. T(n,k) is the least number coprime to all numbers in [n+1, n+k].

Source: https://oeis.org/A391668 (OEIS Foundation, CC BY-SA 4.0).
Credit: @Solfanbtc

Conjectures (OEIS, attributed to Erdős and Pomerance):
1. T(n,k) < (1+o(1)) * log(n), for fixed k >= 2 and sufficiently large n.
2. There exists epsilon > 0 such that T(n, log(n)) >= (2+epsilon)*log(n) infinitely often.

Formalization notes.
* "Least number" means the least integer m ≥ 2: with m = 1 allowed every entry would be 1, while
  the data has T(1,1) = 3 (coprime to 2) and T(2,1) = 2 (coprime to 3). Such an m exists (any
  prime > n + k), so `sInf` gives it. Indices n, k ≥ 1 as in the table.
* Conjecture 1: for every fixed k ≥ 2 and every ε > 0, T(n,k) < (1+ε) log n for all
  sufficiently large n (log is the natural logarithm).
* Conjecture 2: T(n, log n) is read with the second argument ⌊log n⌋, the number of integers in
  the interval of length log n after n.
* Lean #eval of a computable search equivalent to `T` (least m ≥ 2 with gcd 1 against
  n+1, ..., n+k) reproduces rows 1..4, columns 1..6 of the table in the example.
-/

namespace OMA.S_oeis_a391668

open Filter

/-- T(n,k): the least m ≥ 2 coprime to every integer in [n+1, n+k]. -/
noncomputable def T (n k : ℕ) : ℕ :=
  sInf {m | 2 ≤ m ∧ ∀ i ∈ Finset.Icc (n + 1) (n + k), Nat.Coprime m i}

theorem main :
    (∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, (T n k : ℝ) < (1 + ε) * Real.log n) ∧
    (∃ ε : ℝ, 0 < ε ∧
      ∃ᶠ n : ℕ in atTop, (2 + ε) * Real.log n ≤ (T n ⌊Real.log n⌋₊ : ℝ)) := by
  sorry

end OMA.S_oeis_a391668
