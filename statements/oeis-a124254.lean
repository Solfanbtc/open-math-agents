import Mathlib

/-!
# A124254: Forest-and-trees problem: number of trees visible.

Source: https://oeis.org/A124254
Credit: @Solfanbtc

A tree trunk of radius `1/n` (a vertical cylinder, i.e. a closed disk in the plane) is centered
at every lattice point of `ℤ²` except the origin, where the observer stands. A trunk is visible
unless it is completely obscured by other trunks. Here this means: some point `q` of its disk can
be seen, in that the segment from the origin to `q` meets no other trunk. Obstructing disks are
closed, so a sight line tangent to another trunk is blocked. This matches the entry's example:
for `n = 5` the trunk at `(4,3)` is obscured by those at `(3,2)` and `(1,1)`, each tangent to
the line `4y = 3x`. By symmetry the number of visible trunks is divisible by 8, and `a(n)`
(offset 2) is one-eighth of it; e.g. `8·a(5) = 40`.

Conjecture (A. Cicuttin, Feb 24 2023, OEIS %C): `a(n)` is the number of pairs of coprime
numbers `(x, y)` with `1 ≤ x ≤ y` and `x^2 + y^2 < n^2`. The Mathematica program takes
`x, y ≥ 1`. Stated as: for every `n ≥ 2`, the number of visible trunks equals 8 times that
count. (`Set.ncard` is 0 for an infinite set, so the statement also asserts finiteness.) The
coprime count reproduces all 57 listed terms (checked in Python).
-/

namespace OMA.S_oeis_a124254

/-- The closed disk of radius `r` centered at the lattice point `P`. -/
def trunk (r : ℝ) (P : ℤ × ℤ) : Set (ℝ × ℝ) :=
  {q | (q.1 - P.1) ^ 2 + (q.2 - P.2) ^ 2 ≤ r ^ 2}

/-- The trunk at `P ≠ 0` is visible from the origin when the radius is `1/n`. -/
def Visible (n : ℕ) (P : ℤ × ℤ) : Prop :=
  P ≠ 0 ∧ ∃ q ∈ trunk (1 / n) P, ∀ Q : ℤ × ℤ, Q ≠ 0 → Q ≠ P →
    ∀ t ∈ Set.Icc (0 : ℝ) 1, t • q ∉ trunk (1 / n) Q

theorem main : ∀ n : ℕ, 2 ≤ n →
    {P : ℤ × ℤ | Visible n P}.ncard =
      8 * ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
        (fun xy => xy.1 ≤ xy.2 ∧ Nat.Coprime xy.1 xy.2 ∧ xy.1 ^ 2 + xy.2 ^ 2 < n ^ 2)).card := by
  sorry

end OMA.S_oeis_a124254
