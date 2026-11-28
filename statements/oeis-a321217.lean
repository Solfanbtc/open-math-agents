import Mathlib

/-!
# A321217: Genocchi irregular primes.

Source: https://oeis.org/A321217
Credit: @Solfanbtc

The Genocchi numbers are `G_n = 2 (1 - 2^n) B_n` (Bernoulli numbers with Mathlib's convention
`B_1 = -1/2`; for even `n` the convention is irrelevant): `G_2 = -1`, `G_4 = 1`, `G_6 = -3`,
`G_8 = 17`, ... For even `n ≥ 2`, `G_n` is an integer, so "`p` divides `G_n`" is stated as
`p ∣ num(G_n)`. An odd prime `p` is G-irregular if it divides at least one of
`G_2, G_4, ..., G_{p-3}`. A321217 lists them: 17, 31, 37, 41, 43, 59, ...

Conjecture (Hu et al., 2019, OEIS A321217): the asymptotic density of the G-irregular primes
within the primes is `1 - 3A/(2√e) = 0.659776...`, where `A = ∏_p (1 - 1/(p(p-1)))` is Artin's
constant (A005596). We state: `#{G-irregular p ≤ x} / π(x) → 1 - 3A/(2√e)` as `x → ∞`.
Python3 (exact Bernoulli numbers) reproduces all 56 listed terms.
-/

namespace OMA.S_oeis_a321217

open Filter Topology

/-- The Genocchi number `G_n = 2 (1 - 2^n) B_n`. -/
def genocchi (n : ℕ) : ℚ := 2 * (1 - 2 ^ n) * bernoulli n

/-- `p` is a Genocchi irregular prime. -/
def IsGIrregular (p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ ∃ k : ℕ, 1 ≤ k ∧ 2 * k ≤ p - 3 ∧ (p : ℤ) ∣ (genocchi (2 * k)).num

/-- Artin's constant `∏_p (1 - 1/(p(p-1)))`. -/
noncomputable def artin : ℝ := ∏' p : Nat.Primes, (1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)))

/-- Hu et al.'s conjecture on the density of Genocchi irregular primes. -/
theorem main :
    Tendsto (fun x : ℕ => ({p | p ≤ x ∧ IsGIrregular p}.ncard : ℝ) / Nat.primeCounting x)
      atTop (𝓝 (1 - 3 * artin / (2 * Real.sqrt (Real.exp 1)))) := by
  sorry

end OMA.S_oeis_a321217
