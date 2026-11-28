import Mathlib

/-!
# A136289: Start with three pennies touching each other on a tabletop. In each generation, add pennies subject to the rule that a penny can be placed only when (at least) two pennies are already in position to determine its position.

Source: https://oeis.org/A136289
Credit: @Solfanbtc

Pennies have equal radii, so all placed pennies lie on the triangular lattice, written in
coordinates `(i, j) ↦ i + jω`, `ω = e^{iπ/3}`. Two pennies touch when their centers differ by one of
the six unit vectors `(±1, 0), (0, ±1), (1, -1), (-1, 1)`. A new penny's position is determined by
two already placed pennies when it touches both and they touch each other. Generation 0 is three
mutually touching pennies, and generation `n+1` consists of all unoccupied positions determined in
this way by the pennies placed so far, as in R. J. Mathar's Maple program. `a(n)` (offset 0) is
the number of pennies added at generation `n` (`a(0) = 3`): 3, 3, 6, 9, 9, 12, 15, ...

Conjectures (OEIS %F): R. J. Mathar's `a(n) = a(n-3) + 6`, W. I. Hurt's `a(n) = 2n + 1 + ((n+2) mod 3)`,
and two equivalent closed forms. C. Neder (Jun 22 2018, OEIS %C) gives an argument, via Knecht's
labelling, that they are correct. We state Hurt's closed form for all `n ≥ 0`, which implies the
others. Simulated in Python for `n < 40`, matching the data.

In Lean, the candidates for generation `n+1` are the lattice neighbours of the pennies placed so
far; a determined position necessarily touches a placed penny. Evaluated in Lean: `a(0..9) = 3, 3, 6,
9, 9, 12, 15, 15, 18, 21`.
-/

namespace OMA.S_oeis_a136289

/-- The six unit vectors of the triangular lattice. -/
def dirs : Finset (ℤ × ℤ) := {(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)}

/-- Touching pennies. -/
def Adj (p q : ℤ × ℤ) : Prop := p - q ∈ dirs

instance : DecidableRel Adj := fun p q => by unfold Adj; infer_instance

/-- `occ n` is the set of pennies after generation `n`, and `new n` those added at generation `n`. -/
def occNew : ℕ → Finset (ℤ × ℤ) × Finset (ℤ × ℤ)
  | 0 => ({(0, 0), (1, 0), (0, 1)}, {(0, 0), (1, 0), (0, 1)})
  | n + 1 =>
    let occ := (occNew n).1
    let cand := (occ.biUnion fun p => dirs.image (p + ·)) \ occ
    let new := cand.filter fun x => ∃ u ∈ occ, ∃ v ∈ occ, Adj x u ∧ Adj x v ∧ Adj u v
    (occ ∪ new, new)

/-- A136289(n): the number of pennies added at generation `n`. -/
def a (n : ℕ) : ℕ := (occNew n).2.card

theorem main : ∀ n : ℕ, a n = 2 * n + 1 + (n + 2) % 3 := by
  sorry

end OMA.S_oeis_a136289
