import Mathlib

/-!
# A101481: Column 0 of triangular matrix T=A101479, in which row n equals row (n-1) of T^(n-1) followed by '1'.

Source: https://oeis.org/A101481
Credit: @Solfanbtc

A101479 is the lower triangular matrix `T` (rows and columns indexed from 0) whose row `n`
is row `n-1` of the matrix power `T^(n-1)` (only entries `0..n-1`, which depend only on rows
`0..n-1` of `T` since `T` is lower triangular), followed by `1` on the diagonal. Row 0 is `[1]`.
A101481 is `a(n) = T(n, 0)`.

Conjecture (Benedict W. J. Irwin, Nov 29 2016): for `n ≥ 2`, `a(n)` is the value of `n-1`
nested sums of `1`:
`a(2) = Sum_{i=1..1} 1`, `a(3) = Sum_{i=1..1+1} Sum_{j=1..i} 1`,
`a(4) = Sum_{i=1..1+2} Sum_{j=1..i+1} Sum_{k=1..j} 1`, ... that is, with `m = n-1` sums, the
`t`-th index runs over `1..i_(t-1) + (m-t)` with `i_0 = 1`. `nested r u` below is the value of
the innermost `r` sums when the outermost of them has upper bound `u`; the next bound is then
`i + r - 1`. So the conjecture is `a(n) = nested (n-1) (n-1)` for `n ≥ 2`.
Both definitions reproduce the 19 terms of %S, %T, %U in a python check.
-/

namespace OMA.S_oeis_a101481

/-- `tri n i j` is `T(i, j)` for `i < n` (and `0` for `i ≥ n`). -/
def tri : ℕ → ℕ → ℕ → ℤ
  | 0 => fun _ _ => 0
  | n + 1 => fun i j =>
    if i < n then tri n i j
    else if i = n then
      (if j = n then 1
       else if h : j < n then
         ((Matrix.of fun a b : Fin n => tri n a b) ^ (n - 1)) ⟨n - 1, by omega⟩ ⟨j, h⟩
       else 0)
    else 0

/-- `a n = T(n, 0)`, the terms of A101481. -/
def a (n : ℕ) : ℤ := tri (n + 1) n 0

/-- `nested r u`: `r` nested sums, the outermost running over `1..u`, the next one over
`1..i + r - 1` where `i` is the outer index. -/
def nested : ℕ → ℕ → ℕ
  | 0, _ => 1
  | r + 1, u => ∑ i ∈ Finset.Icc 1 u, nested r (i + r - 1)

/-- Irwin's conjecture: `a(n)` equals the nested sum with `n-1` levels, for `n ≥ 2`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → a n = nested (n - 1) (n - 1) := by
  sorry

end OMA.S_oeis_a101481
