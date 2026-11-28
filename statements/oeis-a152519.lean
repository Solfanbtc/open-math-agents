import Mathlib

/-!
# A152519: Numbers k such that 2*A064413(k) = 3*k.

Source: https://oeis.org/A152519
Credit: @Solfanbtc

A064413 is the EKG sequence: `a(1) = 1`, `a(2) = 2`, and for `n ≥ 3`, `a(n)` is the smallest
positive integer not already in the sequence having a common factor (`gcd > 1`) with `a(n-1)`
(definition as in `statements/oeis-a152458.lean`; the next term is the infimum of a nonempty set,
e.g. large multiples of `a(n-1)` are admissible).

The EKG sequence has three "critical lines": `a(k) = k` (A152458: 1, 2, 8, 40, 64),
`2 a(k) = 3k` (A152519: 4, 6, 12, 16, 34, 38, 58, 62) and `2 a(k) = k` (only 10, 14 known).
Conjecture (A. Jasinski, Dec 08 2008, OEIS A152519): the number of points on the 3 critical lines
of the EKG sequence is finite ("and complete?" — the completeness of the known lists is only asked,
not stated). We state that the set of `k ≥ 1` lying on one of the three lines is finite.
(This implies the finiteness conjecture of `oeis-a152458` for the first line, but is stronger.)
Python3: up to `k = 20000` the three lines contain exactly the listed points.
-/

namespace OMA.S_oeis_a152519

/-- The first `n` terms of the EKG sequence, most recent first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | 2 => [2, 1]
  | n + 3 =>
    sInf {m : ℕ | 0 < m ∧ m ∉ terms (n + 2) ∧ 1 < Nat.gcd m ((terms (n + 2)).headD 0)} ::
      terms (n + 2)

/-- A064413(k), the `k`-th term of the EKG sequence (`k ≥ 1`). -/
noncomputable def ekg (k : ℕ) : ℕ := (terms k).headD 0

/-- Jasinski's conjecture: finitely many points of the EKG sequence lie on its three critical
lines `a(k) = k`, `2 a(k) = 3k`, `2 a(k) = k`. -/
theorem main :
    {k : ℕ | 1 ≤ k ∧ (ekg k = k ∨ 2 * ekg k = 3 * k ∨ 2 * ekg k = k)}.Finite := by
  sorry

end OMA.S_oeis_a152519
