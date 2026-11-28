import Mathlib

/-!
# A167809: Number of admissible bases in the postage stamp problem for n denominations and h = 2 stamps.

Source: https://oeis.org/A167809
Credit: @Solfanbtc

A basis `1 = b_1 < b_2 < ... < b_n` is admissible (for `h = 2`) if every `x` with
`1 ≤ x ≤ b_n` is a sum of at most 2 (not necessarily distinct) elements of the basis. We encode a
basis as a finite set `B ⊆ ℕ` of `n` positive integers containing 1; "at most two" summands means
`x = u + v` with `u, v ∈ B ∪ {0}`, and `x ≤ b_n` is written `∃ b ∈ B, x ≤ b`. `a(n)` (offset 1) is the number of admissible bases (a finite
number: each `b_{k+1} ≤ 2 b_k + 1`).
Data: 1, 2, 5, 17, 65, 292, 1434, 7875, 47098, ...

Conjecture (M. Chu, May 16 2022, OEIS A167809): `a(n) ≥ C(n)` for all `n ≥ 1`, where
`C(n) = A000108(n)` is the n-th Catalan number.
Checked: a python3 depth-first count reproduces the terms for `n ≤ 8`, and all 19 listed
terms satisfy the inequality.
-/

namespace OMA.S_oeis_a167809

/-- `B` is an admissible basis with `n` denominations for `h = 2` stamps. -/
def IsAdmissible (n : ℕ) (B : Finset ℕ) : Prop :=
  B.card = n ∧ 1 ∈ B ∧ (∀ b ∈ B, 1 ≤ b) ∧
    ∀ x : ℕ, 1 ≤ x → (∃ b ∈ B, x ≤ b) →
      ∃ u ∈ insert 0 B, ∃ v ∈ insert 0 B, x = u + v

/-- A167809(n): the number of admissible bases. -/
noncomputable def a (n : ℕ) : ℕ := {B : Finset ℕ | IsAdmissible n B}.ncard

/-- Chu's conjecture: `A167809(n) ≥ Catalan(n)` for `n ≥ 1`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → catalan n ≤ a n := by
  sorry

end OMA.S_oeis_a167809
