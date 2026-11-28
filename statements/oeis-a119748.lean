import Mathlib

/-!
# A119748: Numbers that are not the sum of a prime and a (nontrivial, positive) power.

Source: https://oeis.org/A119748
Credit: @Solfanbtc

`n ≥ 1` is a term when `n ≠ p + m^k` for every prime `p`, every `m ≥ 1` and every `k ≥ 2`
(`1 = 1^2` counts as a power: 3 = 2 + 1 is not a term). The known terms are
`1, 2, 5, 1549, 1771561`, the only ones up to `10^10` (Van Buskirk, Robertson). A python check
up to `2 * 10^6` gives exactly the first five.

Claim (C. R. Greathouse IV, entry comment): Hardy and Littlewood's Conjecture H (every large
non-square is a prime plus a square) implies that there are finitely many nonsquare terms. That
implication is immediate, since squares are powers. What is stated here is its conclusion,
which is open: only finitely many terms of A119748 are not perfect squares. (The other remark
in the comment, `a(n) >> n^1.018` from Wang Tianze's exceptional-set bound, is a consequence of
a known theorem and is not stated.)
-/

namespace OMA.S_oeis_a119748

/-- `n` is in A119748: not a prime plus a power `m^k` with `m ≥ 1`, `k ≥ 2`. -/
def IsTerm (n : ℕ) : Prop :=
  1 ≤ n ∧ ¬ ∃ p m k : ℕ, p.Prime ∧ 1 ≤ m ∧ 2 ≤ k ∧ n = p + m ^ k

/-- Conjecture (implied by Hardy–Littlewood's Conjecture H): A119748 has only finitely many
nonsquare terms. -/
theorem main : {n : ℕ | IsTerm n ∧ ¬ IsSquare n}.Finite := by
  sorry

end OMA.S_oeis_a119748
