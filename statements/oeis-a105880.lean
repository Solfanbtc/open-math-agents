import Mathlib

/-!
# A105880: Primes for which -8 is a primitive root.

Source: https://oeis.org/A105880
Credit: @Solfanbtc

A prime `p` is a term iff `-8` is a primitive root modulo `p`: `-8` has multiplicative order
`p - 1` in `ZMod p` (`IsPrimitiveRoot (-8 : ZMod p) (p - 1)`; this excludes `p = 2`, where
`-8 = 0`, and `p = 3`, where `-8 = 1`). Checked with python: this gives exactly the terms of %S,
%T, %U (`5, 23, 29, …, 1439`).

Conjecture (Jianing Song, in the entry, from Artin's conjecture): the number of terms `≤ N` is
asymptotically `(3/5) · C · π(N)`, where `C = ∏_p (1 - 1/(p(p-1))) = 0.3739558…` is Artin's
constant (A005596): the relative density of the terms among the primes is `(3/5) · C`. (Here
`-8 = (-2)^3`, and the factor `3/5 = 3(3-2)/(3^2-3-1)` is the usual correction for cubes.)
Python: the proportion among primes up to `2 · 10^6` is `0.22458`, against `(3/5) C = 0.22437`.
The upstream statement `artin_primitive_roots.parts.i` (Wikipedia/ArtinPrimitiveRootsConjecture)
only asserts some positive density for each such `a`, and its variants for powers take
`a, b ∈ ℕ`; the value `(3/5) C` for `a = -8` is not stated there.
The remarks of the entry that the terms are the members of A105874 not `≡ 1 (mod 3)` and are
`≡ 5, 23 (mod 24)` are elementary and not stated.
-/

namespace OMA.S_oeis_a105880

open Filter Topology

/-- Artin's constant `∏_p (1 - 1/(p(p-1)))`. -/
noncomputable def artinConstant : ℝ :=
  ∏' p : Nat.Primes, (1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)))

/-- `p` is a term: a prime for which `-8` is a primitive root. -/
def IsTerm (p : ℕ) : Prop := p.Prime ∧ IsPrimitiveRoot (-8 : ZMod p) (p - 1)

/-- The terms up to `N`, divided by `π(N)`, tend to `(3/5) · C`. -/
theorem main : Tendsto
    (fun N : ℕ => ({p : ℕ | p ≤ N ∧ IsTerm p}.ncard : ℝ) / {p : ℕ | p ≤ N ∧ p.Prime}.ncard)
    atTop (𝓝 (3 / 5 * artinConstant)) := by
  sorry

end OMA.S_oeis_a105880
