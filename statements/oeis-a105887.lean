import Mathlib

/-!
# A105887: Primes for which -15 is a primitive root.

Source: https://oeis.org/A105887
Credit: @Solfanbtc

`p` is a term iff `-15` generates `(ZMod p)ˣ`, i.e. `-15` has multiplicative order `p - 1` in
`ZMod p` (for `p = 3, 5` it is `0`, of order 0, so they are excluded; `p = 2` is the first term).
Data: 2, 11, 13, 29, 37, 41, ...

From J. Song (2019, in the entry), with `Q(N) = #{p ≤ N : 2 < p, p a term}` and
`Q(N, b) = #{p ≤ N : p ≡ b (mod 15), p a term}`: all terms but 2 are `≡ 7, 11, 13, 14 (mod 15)`,
Artin's conjecture gives `Q(N) ~ (94/95) C N / log N` (`C` Artin's constant), and the
conjecture is
`Q(N, 7) ~ (10/47) Q(N)`, `Q(N, 11) ~ (12/47) Q(N)`, `Q(N, 13) ~ (10/47) Q(N)`,
`Q(N, 14) ~ (15/47) Q(N)`.

Minimal fix: the entry also writes these as `Q(N, 7) ~ (80/95) C Pi(N, 7)`, `(96/95)`, `(80/95)`,
`(120/95)`, with `Pi(N, b) = #{p ≤ N prime : p ≡ b (mod 15)}`. Those constants are off by a factor
of 2: with `Pi(N, b) ~ π(N)/8` and the stated `Q(N)`, the ratios `r/47` give `(160/95) C Pi(N, 7)`
etc., and the entry's own table (`Q(10^8, 7) = 453936` against `(80/95) C Pi(10^8, 7) ≈ 226800`)
agrees with the ratios, not with the `/95` forms. So `main` states the ratio form, for each of the
four classes. (The `Q(N)` asymptotic itself is a case of Artin's conjecture, stated upstream in
`ArtinPrimitiveRootsConjecture`.) python3 reproduces the entry's counts for `N = 10^3, 10^4, 10^5`.
-/

namespace OMA.S_oeis_a105887

open Filter Topology

/-- `p` is a term: a prime for which `-15` is a primitive root. -/
def IsTerm (p : ℕ) : Prop := p.Prime ∧ orderOf (-15 : ZMod p) = p - 1

/-- `Q(N)`: the number of terms `p` with `2 < p ≤ N`. -/
noncomputable def Q (N : ℕ) : ℕ := by
  classical exact ((Finset.Icc 3 N).filter IsTerm).card

/-- `Q(N, b)`: the number of terms `p ≤ N` with `p ≡ b (mod 15)`. -/
noncomputable def Qb (N b : ℕ) : ℕ := by
  classical exact ((Finset.Icc 1 N).filter fun p => IsTerm p ∧ p % 15 = b).card

/-- Song's conjecture: the terms split among the classes 7, 11, 13, 14 mod 15 in the
proportions 10 : 12 : 10 : 15. -/
theorem main :
    Tendsto (fun N : ℕ => (Qb N 7 : ℝ) / Q N) atTop (𝓝 (10 / 47)) ∧
    Tendsto (fun N : ℕ => (Qb N 11 : ℝ) / Q N) atTop (𝓝 (12 / 47)) ∧
    Tendsto (fun N : ℕ => (Qb N 13 : ℝ) / Q N) atTop (𝓝 (10 / 47)) ∧
    Tendsto (fun N : ℕ => (Qb N 14 : ℝ) / Q N) atTop (𝓝 (15 / 47)) := by
  sorry

end OMA.S_oeis_a105887
