import Mathlib

/-!
# A114213: A generalized Pascal triangle modulo 2.

Source: https://oeis.org/A114213
Credit: @Solfanbtc

`T(n, k) = (∑_{j=0}^{n-k} C(k, j) C(n-k, j) (1 + (-1)^j)/2) mod 2` for `0 ≤ k ≤ n` (the sum over
even `j` of `C(k, j) C(n-k, j)`, reduced mod 2), and `T(n, k) = 0` for `k > n`. Rows:
`1; 1, 1; 1, 1, 1; 1, 1, 1, 1; 1, 1, 0, 1, 1; ...`. `T(n, n) = 1`, so the triangle (read as an
integer lower triangular matrix) has an inverse with integer entries, the unique lower
triangular `U` with `U(i, i) = 1` and `U(i, j) = - ∑_{l < i} T(i, l) U(l, j)` for `j < i`
(i.e. `T · U = I`).

Conjecture (P. Barry, 2005, in the entry): the row sums of the inverse are `0^n`, i.e.
`∑_k U(n, k)` is 1 for `n = 0` and 0 for `n ≥ 1`. (This looks elementary: `T(n, 0) = 1` for all
`n`, so `T` maps the first unit vector to the all-ones vector and `U` maps the all-ones vector
back to it. It is stated here as the entry gives it.) `#eval`: the rows of `T` match the data,
and the row sums of `U` are `1, 0, 0, ...` for `n < 16`.
-/

namespace OMA.S_oeis_a114213

/-- `T(n, k)`, A114213 (0 above the diagonal). -/
def T (n k : ℕ) : ℤ :=
  if n < k then 0 else
    ((∑ j ∈ Finset.range (n - k + 1),
      if j % 2 = 0 then Nat.choose k j * Nat.choose (n - k) j else 0) % 2 : ℕ)

/-- The inverse triangle `U = T⁻¹`. -/
def U (i j : ℕ) : ℤ :=
  if i < j then 0 else if i = j then 1 else
    -∑ l : Fin i, T i l * U l j
termination_by i
decreasing_by exact l.isLt

/-- Conjecture: the row sums of the inverse of A114213 are `0^n`. -/
theorem main : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), U n k = if n = 0 then 1 else 0 := by
  sorry

end OMA.S_oeis_a114213
