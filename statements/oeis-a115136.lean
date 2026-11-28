import Mathlib

/-!
# A115136: Row sums of triangle A113647.

Source: https://oeis.org/A115136
Credit: @Solfanbtc

A064062 (generalized Catalan numbers `C(2; n)`): `C2(0) = 1` and, for `n ≥ 1`,
`C2(n) = (∑_{m=0}^{n-1} (n-m) binomial(n-1+m, m) 2^m) / n`: 1, 1, 3, 13, 67, 381, ...
The triangle A113647 (rows `n ≥ 0`, columns `1 ≤ k ≤ n+1`) is given by `T(n, 1) = 1`,
`T(n, n+1) = C2(n+1)` and `T(n, k) = T(n, k-1) + 2 T(n-1, k)` for `2 ≤ k ≤ n`:
`1; 1, 3; 1, 7, 13; 1, 15, 41, 67; ...`. A115136 (offset 0) is `a(n) = ∑_k T(n, k)`:
1, 4, 21, 124, 773, ... (python3 reproduces the 50 listed entries of the triangle and the 21
listed terms of A115136).

Conjecture (R. J. Mathar, 2013, in the entry): for `n ≥ 5`,
`(n+2) a(n) + (-11n-4) a(n-1) + (25n-42) a(n-2) + 5(-n+12) a(n-3) + 2(-13n+20) a(n-4)
 + 8(2n-7) a(n-5) = 0`. python3: true for `5 ≤ n < 300`.
-/

namespace OMA.S_oeis_a115136

/-- A064062, the generalized Catalan numbers `C(2; n)`. -/
def C2 (n : ℕ) : ℕ :=
  if n = 0 then 1 else
    (∑ m ∈ Finset.range n, (n - m) * Nat.choose (n - 1 + m) m * 2 ^ m) / n

/-- Row `n` of the triangle A113647, columns `1, ..., n+1`. -/
def row : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
    let r := row n
    (List.range n).foldl (fun acc i => acc ++ [acc.getLastD 0 + 2 * r.getD (i + 1) 0]) [1] ++
      [C2 (n + 2)]

/-- A115136(n): the sum of row `n`. -/
def a (n : ℕ) : ℤ := ((row n).sum : ℤ)

/-- Mathar's conjectured recurrence. -/
theorem main : ∀ n : ℕ, 5 ≤ n →
    ((n : ℤ) + 2) * a n + (-11 * (n : ℤ) - 4) * a (n - 1) + (25 * (n : ℤ) - 42) * a (n - 2) +
      5 * (-(n : ℤ) + 12) * a (n - 3) + 2 * (-13 * (n : ℤ) + 20) * a (n - 4) +
      8 * (2 * (n : ℤ) - 7) * a (n - 5) = 0 := by
  sorry

end OMA.S_oeis_a115136
