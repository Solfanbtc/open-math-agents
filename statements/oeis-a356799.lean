import Mathlib

/-!
# A356799: Table read by antidiagonals: T(n,k) (n >= 2, k >= 1) is the number of regions formed in a regular 2n-gon by straight line segments

Source: https://oeis.org/A356799
Credit: @Solfanbtc

`T(n, k)` (`n ≥ 2`, `k ≥ 1`) is the number of regions formed in a regular `2n`-gon by the straight
line segments joining the `k + 1` points that divide each side into `k` equal parts to the
equivalent point on the diametrically opposite side.

Model. The vertices are `v m = exp(2πi m / (2n))` in `ℂ`. On side `i` (from `v i` to `v (i+1)`)
the division points are `v i + (j/k)(v (i+1) - v i)`, `0 ≤ j ≤ k`; the equivalent point on the
opposite side (from `v (i+n)` to `v (i+n+1)`) is `v (i+n+1) + (j/k)(v (i+n) - v (i+n+1))`, so
that the segment is perpendicular to both (parallel) sides. Regions are the connected components
of the interior of the polygon minus the union of the segments.
Checks of this reading (python3, arrangement count `1 + #chords + Σ (multiplicity - 1)`):
`T(2, k) = k^2`, `T(3, 1) = 13`, and the whole displayed table for `n = 2..8`, `k = 1..8`.

Conjectured formulas (S. R. Shannon, OEIS A356799), for `n ≥ 3`:
* odd `k`: `T(n,k) = (n^2 - n) k^2 / 2 + n^2 k + (n^2 - 3n + 2)/2` (the stated column formula
  for odd `k`, `(k^2+2k+1) n^2/2 - (k^2+3) n/2 + 1`, is the same polynomial);
* even `k`, `n mod 3 ∈ {1, 2}`: `T(n,k) = (n^2 - n) k^2 / 2 + (⌊n/2⌋ + 1) n k`;
* even `k`, `n ≡ 3 (mod 6)`: `T(n,k) = (2n^2 - 3n) k^2 / 4 + (n^2 + 2n) k / 2`;
* `k = 2`: `T(n,2) = 2 ⌊3n/2⌋ n`.
All are stated together (in `ℚ`). Python3 confirms them for `3 ≤ n ≤ 21`, `1 ≤ k ≤ 8`.
-/

namespace OMA.S_oeis_a356799

/-- The `m`-th vertex of the regular `2n`-gon. -/
noncomputable def vtx (n : ℕ) (m : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (2 * n))

/-- The segment from division point `j` of side `i` to its equivalent point on the opposite side. -/
noncomputable def seg (n k i j : ℕ) : Set ℂ :=
  segment ℝ (vtx n i + ((j : ℂ) / k) * (vtx n (i + 1) - vtx n i))
    (vtx n (i + n + 1) + ((j : ℂ) / k) * (vtx n (i + n) - vtx n (i + n + 1)))

/-- The open region inside the `2n`-gon left after removing all segments. -/
noncomputable def cut (n k : ℕ) : Set ℂ :=
  interior (convexHull ℝ (Set.range fun m : Fin (2 * n) => vtx n m)) \
    ⋃ i ∈ Finset.range (2 * n), ⋃ j ∈ Finset.range (k + 1), seg n k i j

/-- `T(n, k)`: the number of regions. -/
noncomputable def T (n k : ℕ) : ℕ := Nat.card (ConnectedComponents (cut n k))

/-- Shannon's conjectured formulas for the rows of A356799 (and `T(n, 2)`). -/
theorem main : ∀ n k : ℕ, 3 ≤ n → 1 ≤ k →
    (Odd k → (T n k : ℚ) = ((n : ℚ) ^ 2 - n) * k ^ 2 / 2 + (n : ℚ) ^ 2 * k +
        ((n : ℚ) ^ 2 - 3 * n + 2) / 2) ∧
    (Even k → n % 3 ≠ 0 → (T n k : ℚ) = ((n : ℚ) ^ 2 - n) * k ^ 2 / 2 +
        ((n / 2 : ℕ) + 1 : ℚ) * n * k) ∧
    (Even k → n % 6 = 3 → (T n k : ℚ) = (2 * (n : ℚ) ^ 2 - 3 * n) * k ^ 2 / 4 +
        ((n : ℚ) ^ 2 + 2 * n) * k / 2) ∧
    (k = 2 → T n k = 2 * (3 * n / 2) * n) := by
  sorry

end OMA.S_oeis_a356799
