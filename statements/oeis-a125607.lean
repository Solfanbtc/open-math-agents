import Mathlib

/-!
# A125607: Lesser of the smallest pair of consecutive positive reduced quadratic residues modulo p = prime(n) > 5.

Source: https://oeis.org/A125607
Credit: @Solfanbtc

For `n ≥ 4` (offset 4, `p = prime(n) ≥ 7`), `a(n)` is the least `r ≥ 1` such that `r` and
`r + 1` are both nonzero quadratic residues modulo `p`, with `r + 1 < p`. E.g. modulo 13 the
residues are 1, 3, 4, 9, 10, 12, so `a(6) = 3`. The entry proves that `a(n)` always exists and is
1, 3, 4, 6 or 9. The definition below, recomputed in Python, matches the data for
`4 ≤ n < 40`.

Conjecture (OEIS %C): the constant `0.133141413191633911131141331131441391... =
Σ_{n ≥ 4} a(n) / 10^(n-3)` is irrational. In Lean `prime(n) = Nat.nth Nat.Prime (n - 1)`, and the
sum is reindexed as `Σ_{m ≥ 0} a(m+4) / 10^(m+1)`.
-/

namespace OMA.S_oeis_a125607

/-- `r` is a nonzero quadratic residue modulo `p`, with `1 ≤ r < p`. -/
def IsQR (p r : ℕ) : Prop := 1 ≤ r ∧ r < p ∧ ∃ x < p, x ^ 2 % p = r

/-- A125607(n) for `n ≥ 4`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {r : ℕ | IsQR (Nat.nth Nat.Prime (n - 1)) r ∧ IsQR (Nat.nth Nat.Prime (n - 1)) (r + 1)}

theorem main : Irrational (∑' m : ℕ, (a (m + 4) : ℝ) / 10 ^ (m + 1)) := by
  sorry

end OMA.S_oeis_a125607
