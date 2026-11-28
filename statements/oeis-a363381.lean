import Mathlib

/-!
# A363381: a(n) is the number of distinct n-cell patterns (or quasi-polyominoes) that tile an n X n square.

Source: https://oeis.org/A363381
Credit: @Solfanbtc

An `n`-cell pattern of the `n × n` square is a set of `n` unit cells of the square (not necessarily
connected) such that `n` copies of it, each obtained by a rigid transformation (rotation,
reflection, translation of the square lattice), tile the `n × n` square; patterns that differ by a
rigid transformation are counted once. `a(n)` is the number of such patterns:
1, 2, 1, 60, 1, 102, 1, 62714. The `1 × n` bar always works.

Conjecture (A. Young, OEIS A363381): for an `n × n` square with `n` an odd prime, there is only one
`n`-cell pattern. Since the bar is always a pattern, this says: every `n`-cell pattern of the
`n × n` square is congruent to the `1 × n` bar. (The entry notes this is equivalent to the
Young–Young conjecture "an odd `n ≥ 3` is prime iff there is only one pattern", composite `n`
having a second, rectangular pattern.)

Model: cells are `ℤ²`; the square is `[0, n)²`; the rigid transformations are the maps
`v ↦ g v + t` with `g` one of the 8 orthogonal symmetries of `ℤ²` and `t ∈ ℤ²`.
-/

namespace OMA.S_oeis_a363381

/-- The 8 orthogonal symmetries of the square lattice. -/
def orth (r : Fin 8) (v : ℤ × ℤ) : ℤ × ℤ :=
  match r with
  | 0 => (v.1, v.2)
  | 1 => (-v.2, v.1)
  | 2 => (-v.1, -v.2)
  | 3 => (v.2, -v.1)
  | 4 => (v.2, v.1)
  | 5 => (-v.1, v.2)
  | 6 => (-v.2, -v.1)
  | 7 => (v.1, -v.2)

/-- The rigid transformation `v ↦ orth r v + t`. -/
def iso (r : Fin 8) (t : ℤ × ℤ) (v : ℤ × ℤ) : ℤ × ℤ := (orth r v + t)

/-- The `n × n` square of cells. -/
def square (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.range n) ×ˢ (Finset.range n)).image fun p => ((p.1 : ℤ), (p.2 : ℤ))

/-- The `1 × n` bar. -/
def bar (n : ℕ) : Finset (ℤ × ℤ) := (Finset.range n).image fun i : ℕ => ((i : ℤ), (0 : ℤ))

/-- `n` rigid copies of `P` tile the `n × n` square. -/
def Tiles (n : ℕ) (P : Finset (ℤ × ℤ)) : Prop :=
  ∃ g : Fin n → Fin 8 × (ℤ × ℤ),
    (∀ i, P.image (iso (g i).1 (g i).2) ⊆ square n) ∧
    ∀ c ∈ square n, ∃! i, c ∈ P.image (iso (g i).1 (g i).2)

/-- Young's conjecture: for an odd prime `p`, every `p`-cell pattern of the `p × p` square is
congruent to the `1 × p` bar. -/
theorem main : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ P : Finset (ℤ × ℤ), P ⊆ square p → P.card = p →
    Tiles p P → ∃ r : Fin 8, ∃ t : ℤ × ℤ, P.image (iso r t) = bar p := by
  sorry

end OMA.S_oeis_a363381
