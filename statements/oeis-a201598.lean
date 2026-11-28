import Mathlib

/-!
# A201598: Record (maximal) gaps between prime triples (p, p+2, p+6).

Source: https://oeis.org/A201598
Credit: @Solfanbtc

Claim (entry comment, suggested by the data): maximal gaps between prime triples (p, p+2, p+6)
are O(log^4(p)).

Stated as: there are C and N such that for any two consecutive such triples with initial primes
N ≤ p < q (no triple starts strictly between them), q - p ≤ C·(log p)^4. A bound for all gaps is
the same as a bound for the record gaps, because (log p)^4 is increasing: a non-record gap
starting at p is at most the preceding record gap, which starts at some p' ≤ p. Measuring with
log p or log q makes no difference to an O-bound, since then log q / log p → 1. (The entry's
formula section also gives the sharper empirical bound gap < 0.35·(log q)^4, with q the prime at
the end of the gap, "without rigorous proof"; that bound would imply this statement.) Example from
the entry: the triples starting at 5 and 11 give the first gap, a(1) = 6.
-/

namespace OMA.S_oeis_a201598

/-- p starts a prime triple (p, p+2, p+6). -/
def IsTriple (p : ℕ) : Prop := p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime

theorem main :
    ∃ C : ℝ, ∃ N : ℕ, ∀ p q : ℕ, N ≤ p → IsTriple p → IsTriple q → p < q →
      (∀ r : ℕ, p < r → r < q → ¬ IsTriple r) → ((q : ℝ) - p) ≤ C * Real.log p ^ 4 := by
  sorry

end OMA.S_oeis_a201598
