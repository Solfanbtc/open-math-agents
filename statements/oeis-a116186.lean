import Mathlib

/-!
# A116186: Decimal expansion of real part of i^(i^i), that is, Re(i^(i^i)).

Source: https://oeis.org/A116186
Credit: @Solfanbtc

With principal powers, `i^i = e^(-π/2)` and `i^(i^i) = exp(i (π/2) e^(-π/2))`, whose real
part `cos((π/2) e^(-π/2))` is the constant of A116186. In Lean, `Complex.I ^ (Complex.I ^
Complex.I)` is this principal complex power (`Complex.cpow`).

Claim (entry comment): if Schanuel's conjecture is true, then `i^i^i` is transcendental. This
is a theorem of D. Marques and J. Sondow, Schanuel's conjecture and algebraic powers `z^w` and
`w^z` with `z` and `w` transcendental, East-West J. Math. 12 (2010), 75-84, p. 79
(arXiv:1010.6216). So `main` is a known conditional result; the unconditional transcendence
of `i^i^i` is open.

Schanuel's conjecture is written as in formal-conjectures (`Wikipedia/Schanuel.lean`): for
`ℚ`-linearly independent `z_1, ..., z_n ∈ ℂ`, the field `ℚ(z_1, ..., z_n, e^{z_1}, ...,
e^{z_n})` has transcendence degree at least `n` over `ℚ`.
-/

namespace OMA.S_oeis_a116186

open IntermediateField

/-- Schanuel's conjecture. -/
def SchanuelConjecture : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    n ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

/-- Marques–Sondow: Schanuel's conjecture implies that `i^(i^i)` is transcendental. -/
theorem main : SchanuelConjecture → Transcendental ℚ (Complex.I ^ (Complex.I ^ Complex.I)) := by
  sorry

end OMA.S_oeis_a116186
