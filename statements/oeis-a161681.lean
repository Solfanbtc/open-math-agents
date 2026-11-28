import Mathlib

/-!
# A161681: Primes that are the difference between a cube and a square (conjectured values).

Source: https://oeis.org/A161681
Credit: @Solfanbtc

A161681 lists the primes of the form `x^3 - y^2` with positive integers `x, y` (the entry's
program ranges over `x, y ≥ 1`): 2, 7, 11, 13, 19, 23, 47, ... (e.g. `11 = 3^3 - 4^2 = 15^3 - 58^2`).

Conjectures (C. Hilliard, OEIS A161681), stated together:
1. the number of primes of the form `x^3 - y^2` is infinite;
2. the number of representations ("duplicates") of a given prime `p` as `x^3 - y^2` is finite.
(The second is in fact a theorem: `y^2 = x^3 - p` is a Mordell curve, which has finitely many
integral points by the theorems of Mordell and Siegel; it is stated faithfully as in the entry.)
The entry's further questions (which primes are missing, "undecidable sequence") are not precise
claims and are not stated.
-/

namespace OMA.S_oeis_a161681

/-- Hilliard's two conjectures on primes `x^3 - y^2`. -/
theorem main :
    {p : ℕ | p.Prime ∧ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ (p : ℤ) = (x : ℤ) ^ 3 - (y : ℤ) ^ 2}.Infinite ∧
    ∀ p : ℕ, p.Prime →
      {xy : ℕ × ℕ | 0 < xy.1 ∧ 0 < xy.2 ∧ (p : ℤ) = (xy.1 : ℤ) ^ 3 - (xy.2 : ℤ) ^ 2}.Finite := by
  sorry

end OMA.S_oeis_a161681
