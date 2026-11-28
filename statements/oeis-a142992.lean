import Mathlib

/-!
# A142992: Square array, read by ascending antidiagonals, of the crystal ball sequences for the root lattices of type C_n.

Source: https://oeis.org/A142992
Credit: @Solfanbtc

`T(n, k) = ∑_{i=0}^{n} C(2n, 2i) C(k+i, n)` (formula section of the entry), the number of points
`v` of the lattice `C_n` with `‖v‖ ≤ k`. Read by ascending antidiagonals:
1, 1, 1, 1, 3, 1, 1, 9, 5, 1, ... (python3 reproduces the 28 listed terms).

The entry proves series acceleration formulas for `log 2` from the rows and columns of `T` and
says that "for the main diagonal calculation suggests the result"
`2 log 2 = 4/3 + ∑_{n ≥ 1} (-1)^(n+1) (5n + 3) / (n (n+1) T(n, n) T(n+1, n+1))`;
this conjectural diagonal formula is `main` (the summation index is shifted to start at 0).
python3 (exact partial sum to `n = 29`): agrees with `2 log 2` to double precision.
-/

namespace OMA.S_oeis_a142992

/-- `T(n, k)`, the crystal ball sequences of the `C_n` lattices. -/
def T (n k : ℕ) : ℕ := ∑ i ∈ Finset.range (n + 1), Nat.choose (2 * n) (2 * i) * Nat.choose (k + i) n

/-- The conjectured diagonal series for `log 2`. -/
theorem main : HasSum (fun m : ℕ => (-1 : ℝ) ^ (m + 2) * (5 * ((m : ℝ) + 1) + 3) /
      (((m : ℝ) + 1) * ((m : ℝ) + 2) * (T (m + 1) (m + 1) : ℝ) * (T (m + 2) (m + 2) : ℝ)))
    (2 * Real.log 2 - 4 / 3) := by
  sorry

end OMA.S_oeis_a142992
