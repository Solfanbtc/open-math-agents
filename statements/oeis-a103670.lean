import Mathlib

/-!
# A103670: Smallest m such that A102730(m) = n.

Source: https://oeis.org/A103670
Credit: @Solfanbtc

A102730(m) is the number of `k ∈ {0, …, m}` such that the binary expansion of `k!` is a
contiguous substring of the binary expansion of `m!` (`k = 0` and `k = 1` are both counted).
Reversing both words preserves contiguous containment, so Lean's least-significant-digit-first
`Nat.digits 2` is used. `a(n)` (`n ≥ 1`) is the least `m` with A102730(m) = n.
Checked with python: the first `m` with A102730(m) = n, for `n = 1..11`, are
`0, 1, 2, 3, 4, 5, 8, 23, 117, 155, 1410`, as in %S.

Reinhard Zumkeller conjectured (at A102730) that A102730 is bounded, i.e. this sequence is
finite. The conjecture of this entry is the contrary one (Charles R Greathouse IV): `a(n)` exists
for every `n ≥ 1`, and `a(n) ≪ n^n`. Both parts are stated: every `n ≥ 1` is a value of A102730,
and some `m ≤ C · n^n` with A102730(m) = n exists for a constant `C` (so the least one,
`a(n)`, is `≤ C · n^n`). This is stronger than the unboundedness of A102730 stated in
`statements/oeis-a102730.lean`, since A102730 can jump by more than 1.
-/

namespace OMA.S_oeis_a103670

/-- The binary expansion of `k!` occurs in that of `m!`. -/
def Occurs (k m : ℕ) : Prop :=
  (Nat.digits 2 k.factorial).IsInfix (Nat.digits 2 m.factorial)

instance (k m : ℕ) : Decidable (Occurs k m) := by unfold Occurs; infer_instance

/-- A102730. -/
def A102730 (m : ℕ) : ℕ := ((Finset.range (m + 1)).filter fun k => Occurs k m).card

/-- Every `n ≥ 1` is a value of A102730, and the least `m` with A102730(m) = n is `O(n^n)`. -/
theorem main : (∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, A102730 m = n) ∧
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, A102730 m = n ∧ (m : ℝ) ≤ C * (n : ℝ) ^ n := by
  sorry

end OMA.S_oeis_a103670
