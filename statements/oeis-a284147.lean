import Mathlib

/-!
# A284147: 3-untouchable numbers.

Source: https://oeis.org/A284147 (OEIS Foundation, CC BY-SA 4.0). Reference: P. Pollack and
C. Pomerance, "Some problems of Erdős on the sum-of-divisors function", Trans. Amer. Math. Soc.
Ser. B 3 (2016), 1-26, as cited in the entry.
Credit: @Solfanbtc

Conjecture (OEIS comment): Let sigma(n) denote the sum of divisors of n, and s(n) := sigma(n) - n,
with the convention that s(0) = 0. Untouchable numbers are those numbers that do not lie in the
image of s(n). In 2016, Pollack and Pomerance conjectured that the set of untouchable numbers has
a natural asymptotic density.

Formalization notes.
* s(n) is the sum of the proper divisors of n (`Nat.properDivisors`), which is σ(n) - n for
  n ≥ 1 and 0 for n = 0, the entry's convention.
* A natural number m is untouchable iff m ≠ s(n) for every n ≥ 0.
* "Has a natural asymptotic density": the proportion of untouchable numbers below N converges
  as N → ∞.
* The entry's other comment ("does the set of 3-untouchable numbers have a natural asymptotic
  density?") is a question, not a conjecture, and is not stated. The Pollack–Pomerance
  conjecture is only mentioned in docstrings of FormalConjectures/ErdosProblems/418.lean and
  955.lean, which state the (proved) positive lower density, not the existence of the density.
-/

namespace OMA.S_oeis_a284147

open Filter Topology

/-- s(n) = σ(n) - n, with s(0) = 0. -/
def s (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d

/-- m is untouchable: it is not in the image of s. -/
def IsUntouchable (m : ℕ) : Prop := ∀ n : ℕ, s n ≠ m

theorem main :
    ∃ δ : ℝ, Tendsto (fun N : ℕ => ({m : ℕ | m < N ∧ IsUntouchable m}.ncard : ℝ) / (N : ℝ))
      atTop (𝓝 δ) := by
  sorry

end OMA.S_oeis_a284147
