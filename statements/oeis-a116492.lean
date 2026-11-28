import Mathlib

/-!
# A116492: Number of partitions of n into distinct odious numbers.

Source: https://oeis.org/A116492
Credit: @Solfanbtc

Odious numbers (A000069) are the `k ≥ 1` with an odd number of 1's in their binary expansion
(1, 2, 4, 7, 8, 11, ...). `a(n)` (offset 0) is the number of partitions of `n` into distinct
odious parts: 1, 1, 1, 1, 1, 1, 1, 2, 2, ...

Conjecture (V. Kotesovec, Jul 06 2025, in the entry):
`a(n) ~ c · exp(π √(n/6)) / n^(3/4)`, where `c = 0.26864248...`. The constant is only given by
its digits, so `main` states: there is `c` with `0.26864248 ≤ c < 0.26864249` such that `a(n)` is
asymptotically equivalent to `c · exp(π √(n/6)) / n^(3/4)` (as in the statement of the companion
conjecture for A067590, `OMA.S_oeis_a067590`, partitions into odious parts, not necessarily
distinct, with a different constant and exponents).

python3 (exact counts up to `n = 12000`): the definition reproduces the data, and the ratio
`a(n) / (exp(π √(n/6)) / n^(3/4))` is 0.26625, 0.26695, 0.26745, 0.26780, 0.26796 at
`n = 1000, 2000, 4000, 8000, 12000`, increasing slowly towards the stated value.
-/

namespace OMA.S_oeis_a116492

open Filter Asymptotics

/-- `k` is odious: an odd number of 1's in base 2. -/
def Odious (k : ℕ) : Prop := Odd (Nat.digits 2 k).sum

instance : DecidablePred Odious := fun k => by unfold Odious; infer_instance

/-- `a(n)`: the number of partitions of `n` into distinct odious parts. -/
def a (n : ℕ) : ℕ := ((Nat.Partition.distincts n).filter fun p => ∀ i ∈ p.parts, Odious i).card

/-- Kotesovec's conjecture: `a(n) ~ c exp(π √(n/6)) / n^(3/4)` with `c = 0.26864248...`. -/
theorem main : ∃ c : ℝ, (0.26864248 : ℝ) ≤ c ∧ c < 0.26864249 ∧
    (fun n : ℕ => (a n : ℝ)) ~[atTop]
      (fun n : ℕ => c * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6)) / (n : ℝ) ^ ((3 : ℝ) / 4)) := by
  sorry

end OMA.S_oeis_a116492
