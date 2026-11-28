import Mathlib

/-!
# A326411: Triangle T(n,k) read by rows: T(n,k) = the number of ways of seating n people around a table for the second time so that k pairs a

Source: https://oeis.org/A326411
Credit: @Solfanbtc

`T(n, k)` is the number of ways of seating `n` people around a round table a second time so that
exactly `k` of the `n` neighbouring pairs of the first seating are neighbours again, where
seatings differing by a rotation or a reflection count as one. For `n ≥ 3` the dihedral group of
order `2n` acts freely on the `n!` seatings, so `T(n, k)` is the number of permutations
`σ` of `Fin n` (person `σ i` in seat `i`; the first seating is the identity) keeping exactly `k`
neighbouring pairs, divided by `2n`. A pair is kept when `σ i` and `σ (i + 1 mod n)` are
neighbours in the first seating, i.e. differ by `±1 mod n`. (Brute force with this definition
reproduces the triangle's rows `n = 3..10`; Poulet's recurrence in the entry reproduces all
listed terms.)

Conjectures (OEIS A326411, "see Poulet"):
`T(n,n-4) = (25/24)n^4 + (23/12)n^3 - (169/24)n^2 + (85/12)n - 3` for `n > 5`,
`T(n,n-5) = (26/15)n^5 + (25/6)n^4 - (83/6)n^3 + (221/6)n^2 - (299/10)n + 13` for `n > 5`,
`T(n,n-6) = (707/240)n^6 + (2037/240)n^5 - (413/16)n^4 + (2233/16)n^3 - (2777/15)n^2
+ (3739/20)n - 57` for `n > 6`.
Minimal index fix: read literally these fail at once (`T(6,2) = 15`, while the first polynomial
at 6 is 1550 = T(12,8)). The polynomials are evaluated at the number `m` of kept pairs: python3
(Poulet's recurrence, checked against brute force) gives `T(m+4, m) = p_4(m)`,
`T(m+5, m) = p_5(m)` and `T(m+6, m) = p_6(m)` for every `m ≥ 1` with `m + 6 ≤ 25`. We therefore
state `T(m+4, m) = p_4(m)`, `T(m+5, m) = p_5(m)` for `m > 5` and `T(m+6, m) = p_6(m)` for
`m > 6`, keeping the stated ranges.
-/

namespace OMA.S_oeis_a326411

open Equiv

/-- The number of first-seating neighbour pairs kept by the seating `σ`. -/
def kept (n : ℕ) (σ : Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun i : Fin n =>
    ((σ (finRotate n i) : ℕ) + n - σ i) % n = 1 ∨ ((σ (finRotate n i) : ℕ) + n - σ i) % n = n - 1).card

/-- `T(n, k)` for `n ≥ 3`: seatings up to rotation and reflection keeping exactly `k` pairs. -/
def T (n k : ℕ) : ℚ :=
  ((Finset.univ.filter fun σ : Perm (Fin n) => kept n σ = k).card : ℚ) / (2 * n)

/-- Poulet's polynomials for `T(m+4, m)`, `T(m+5, m)` and `T(m+6, m)` (index-corrected). -/
theorem main :
    (∀ m : ℕ, 5 < m → T (m + 4) m = 25 / 24 * (m : ℚ) ^ 4 + 23 / 12 * (m : ℚ) ^ 3 -
      169 / 24 * (m : ℚ) ^ 2 + 85 / 12 * m - 3) ∧
    (∀ m : ℕ, 5 < m → T (m + 5) m = 26 / 15 * (m : ℚ) ^ 5 + 25 / 6 * (m : ℚ) ^ 4 -
      83 / 6 * (m : ℚ) ^ 3 + 221 / 6 * (m : ℚ) ^ 2 - 299 / 10 * m + 13) ∧
    (∀ m : ℕ, 6 < m → T (m + 6) m = 707 / 240 * (m : ℚ) ^ 6 + 2037 / 240 * (m : ℚ) ^ 5 -
      413 / 16 * (m : ℚ) ^ 4 + 2233 / 16 * (m : ℚ) ^ 3 - 2777 / 15 * (m : ℚ) ^ 2 +
      3739 / 20 * m - 57) := by
  sorry

end OMA.S_oeis_a326411
