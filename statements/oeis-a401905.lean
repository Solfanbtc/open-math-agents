import Mathlib

/-!
# A401905: Least m >= 0 such that k/2^n is a fusible number for every k >= m.

Source: https://oeis.org/A401905
Credit: @Solfanbtc

Claim (entry comment): the least fusible number greater than 5/2 is 5/2 + 2^(-51). The entry
derives this from the value a(52) = 5·2^51 + 2 (via its formula a(n) = 2^n·x(n) + 2, which gives
x(52) = 5/2), and notes that it is the value predicted by the Main Conjecture in J. Xu's survey of
fusible numbers (Table 1). The value a(52) is not among the listed terms, so the claim is stated
here as given.

Definition (entry comment, as in the upstream file Paper/FusibleNumber.lean): the fusible numbers
form the smallest set F of rationals containing 0 such that (x + y + 1)/2 ∈ F whenever x, y ∈ F and
|x - y| < 1. Fusible numbers are well-ordered, so "least fusible number greater than 5/2" is stated
as: 5/2 + 1/2^51 is fusible, and every fusible x > 5/2 satisfies x ≥ 5/2 + 1/2^51.
-/

namespace OMA.S_oeis_a401905

/-- Fusible numbers. -/
inductive IsFusible : ℚ → Prop
  | zero : IsFusible 0
  | fuse (a b : ℚ) : IsFusible a → IsFusible b → |a - b| < 1 → IsFusible ((a + b + 1) / 2)

theorem main :
    IsFusible (5 / 2 + 1 / 2 ^ 51) ∧ ∀ x : ℚ, IsFusible x → 5 / 2 < x → 5 / 2 + 1 / 2 ^ 51 ≤ x := by
  sorry

end OMA.S_oeis_a401905
