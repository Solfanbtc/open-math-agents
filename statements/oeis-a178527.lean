import Mathlib

/-!
# A178527: Primes p such that either p - 2 or p + 2 has more than two distinct prime divisors.

Source: https://oeis.org/A178527
Credit: @Solfanbtc

A178527 lists the primes `p` such that `p - 2` or `p + 2` has more than two distinct prime
divisors: 103, 107, 163, 167, 193, ... A cousin prime is a prime `p` belonging to a cousin pair,
i.e. with `p + 4` or `p - 4` prime.

Conjectures (V. Shevelev, OEIS A178527): "(1) [the] sequence contains almost all cousin primes;
(2) for `x ≥ 107`, `c(x)/A(x) > C(x)/π(x)`, where `A(x)`, `c(x)` and `C(x)` are the counting
functions for this sequence, cousin [primes] in this sequence and all cousin [primes]".
Reading: `c(x)` counts the cousin primes `≤ x` that are in the sequence and `C(x)` all cousin primes
`≤ x`; (1) is `c(x)/C(x) → 1`. With this reading (2) holds for all `107 ≤ x < 3·10^5` (python3).
The alternative reading counting *pairs* `(p, p+4)` with both members in the sequence is false
already at `x = 593` (and for almost all larger `x` checked), so it is not the intended claim.
We state both conjectures; (2) is written as `c(x) π(x) > C(x) A(x)` (`A(x) > 0` for `x ≥ 107`).
-/

namespace OMA.S_oeis_a178527

open Filter Topology

/-- `p` is in A178527. -/
def InSeq (p : ℕ) : Prop := p.Prime ∧ (2 < (p - 2).primeFactors.card ∨ 2 < (p + 2).primeFactors.card)

/-- `p` is a cousin prime. -/
def IsCousin (p : ℕ) : Prop := p.Prime ∧ ((p + 4).Prime ∨ (4 ≤ p ∧ (p - 4).Prime))

/-- `A(x)`: terms of the sequence up to `x`. -/
noncomputable def A (x : ℕ) : ℕ := {p | p ≤ x ∧ InSeq p}.ncard

/-- `c(x)`: cousin primes up to `x` in the sequence. -/
noncomputable def c (x : ℕ) : ℕ := {p | p ≤ x ∧ InSeq p ∧ IsCousin p}.ncard

/-- `C(x)`: cousin primes up to `x`. -/
noncomputable def C (x : ℕ) : ℕ := {p | p ≤ x ∧ IsCousin p}.ncard

/-- Shevelev's two conjectures. -/
theorem main :
    Tendsto (fun x : ℕ => (c x : ℝ) / C x) atTop (𝓝 1) ∧
    ∀ x : ℕ, 107 ≤ x → C x * A x < c x * Nat.primeCounting x := by
  sorry

end OMA.S_oeis_a178527
