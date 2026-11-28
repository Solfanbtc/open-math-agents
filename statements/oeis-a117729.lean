import Mathlib

/-!
# A117729: Orders k of cyclic groups C_k such that the map "G -> Automorphism group of G" eventually reaches the trivial group when started at C_k.

Source: https://oeis.org/A117729
Credit: @Solfanbtc

`Aut(C_k) ≅ (ℤ/kℤ)ˣ`, of order `φ(k)`; by J. Song's comment in the entry, `k` is a term iff every
step of the iteration is a cyclic group, i.e. `(ℤ/mℤ)ˣ` is cyclic for every `m` in
`k, φ(k), φ(φ(k)), ...` (these reach 1, where the group is trivial). This is the membership
predicate used below (python3: it gives 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 18, ... as listed).

A003434(k) is the number of iterations of Euler's `φ` needed to reach 1 from `k`, A185816(k) the
number of iterations of Carmichael's `λ` (`λ(k)` = exponent of `(ℤ/kℤ)ˣ`).

Conjecture (P. Schorn, 2021, in the entry): if A003434(k) = A185816(k), then `k` is a term
(verified for `k ≤ 10^9`, per the entry; python3: for `k ≤ 20000`).
-/

namespace OMA.S_oeis_a117729

/-- Carmichael's function `λ(k)`, the exponent of `(ℤ/kℤ)ˣ`. -/
noncomputable def carmichael (k : ℕ) : ℕ := Monoid.exponent (ZMod k)ˣ

/-- A003434(k): the number of iterations of `φ` from `k` to 1. -/
noncomputable def stepsPhi (k : ℕ) : ℕ := sInf {i : ℕ | Nat.totient^[i] k = 1}

/-- A185816(k): the number of iterations of `λ` from `k` to 1. -/
noncomputable def stepsLambda (k : ℕ) : ℕ := sInf {i : ℕ | carmichael^[i] k = 1}

/-- `k` is a term of A117729: all groups `(ℤ/mℤ)ˣ`, `m = φ^i(k)`, are cyclic. -/
def IsTerm (k : ℕ) : Prop := ∀ i : ℕ, IsCyclic (ZMod (Nat.totient^[i] k))ˣ

/-- Schorn's conjecture: equal numbers of `φ`- and `λ`-iterations to reach 1 force `k` to be a
term of A117729. -/
theorem main : ∀ k : ℕ, 1 ≤ k → stepsPhi k = stepsLambda k → IsTerm k := by
  sorry

end OMA.S_oeis_a117729
