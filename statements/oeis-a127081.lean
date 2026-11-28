import Mathlib

/-!
# A127081: One-sided kissing number for spheres in n-dimensional Euclidean space.

Source: https://oeis.org/A127081
Credit: @Solfanbtc

Musin's definition (quoted in the entry): let `H` be a closed half-space of `ℝ^n` and `S` a unit
sphere in `H` touching the supporting hyperplane of `H`; the one-sided kissing number `B(n)` is
the maximal number of nonoverlapping unit spheres in `H` that touch `S`.

Model. Take `H = {x | ⟨x, e⟩ ≥ 0}` with `e = EuclideanSpace.single 0 1` and `S` centred at `e`. A
unit sphere touching `S` has centre `e + 2u` with `‖u‖ = 1`; it lies in `H` iff `⟨e + 2u, e⟩ ≥ 1`,
i.e. `⟨u, e⟩ ≥ 0`; two of them do not overlap (disjoint interiors) iff `‖2u - 2v‖ ≥ 2`, i.e.
`‖u - v‖ ≥ 1`. So `B(n)` is the largest `N` admitting unit vectors `u_1, …, u_N` with
`⟨u_i, e⟩ ≥ 0` and `‖u_i - u_j‖ ≥ 1` for `i ≠ j` (`IsConfig (n - 1) N`, the dimension being
written `d + 1`). This gives `B(1) = 1` and
`B(2) = 4` (angles `0°, 60°, 120°, 180°`), as in %S (`1, 4, 9, 18`).

Conjectures (Musin, in the entry): `B(5) = 32` and `B(24) = 144855`, stated as: `32` (resp.
`144855`) is the greatest `N` for which a configuration exists. (The entry also notes
`B(8) = 183`.)
-/

namespace OMA.S_oeis_a127081

open scoped RealInnerProductSpace

/-- `N` unit vectors of `ℝ^(d+1)` in the closed half-space `⟨·, e⟩ ≥ 0` at mutual distance
`≥ 1` (the dimension is written `d + 1` so that the coordinate `0` exists). -/
def IsConfig (d N : ℕ) : Prop :=
  ∃ u : Fin N → EuclideanSpace ℝ (Fin (d + 1)),
    (∀ i, ‖u i‖ = 1) ∧
    (∀ i, 0 ≤ ⟪u i, EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)⟫) ∧
    (∀ i j, i ≠ j → 1 ≤ ‖u i - u j‖)

/-- Musin's conjectures: `B(5) = 32` and `B(24) = 144855` (dimensions `4 + 1` and `23 + 1`). -/
theorem main : IsGreatest {N : ℕ | IsConfig 4 N} 32 ∧
    IsGreatest {N : ℕ | IsConfig 23 N} 144855 := by
  sorry

end OMA.S_oeis_a127081
