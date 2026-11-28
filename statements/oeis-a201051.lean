import Mathlib

/-!
# A201051: Record (maximal) gaps between prime septuplets (p, p+2, p+6, p+8, p+12, p+18, p+20).

Source: https://oeis.org/A201051
Credit: @Solfanbtc

Claim (entry comment, suggested by the data): maximal gaps between prime septuplets
(p, p+2, p+6, p+8, p+12, p+18, p+20) are O(log^8(p)).

Stated as: there are C and N such that for any two consecutive such septuplets with initial primes
N ≤ p < q (no septuplet starts strictly between them), q - p ≤ C·(log p)^8. A bound for all gaps
is the same as a bound for the record gaps, because (log p)^8 is increasing: a non-record gap
starting at p is at most the preceding record gap, which starts at some p' ≤ p. Measuring with
log p (start of the gap) or log q (end) makes no difference to an O-bound, since then
log q / log p → 1. (The entry's formula section also gives the sharper empirical bound
gap < 0.02·(log q)^8, with q the prime at the end of the gap, "without rigorous proof"; that
bound would imply this statement.) Example from the entry: the first gap is 165701 - 11 = 165690.
-/

namespace OMA.S_oeis_a201051

/-- p starts a prime septuplet (p, p+2, p+6, p+8, p+12, p+18, p+20). -/
def IsSept (p : ℕ) : Prop :=
  p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime ∧ (p + 8).Prime ∧ (p + 12).Prime ∧ (p + 18).Prime ∧
    (p + 20).Prime

theorem main :
    ∃ C : ℝ, ∃ N : ℕ, ∀ p q : ℕ, N ≤ p → IsSept p → IsSept q → p < q →
      (∀ r : ℕ, p < r → r < q → ¬ IsSept r) → ((q : ℝ) - p) ≤ C * Real.log p ^ 8 := by
  sorry

end OMA.S_oeis_a201051
