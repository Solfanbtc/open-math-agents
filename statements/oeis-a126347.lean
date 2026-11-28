import Mathlib

/-!
# A126347: Triangle, read by rows, where row n lists coefficients of q in B(n,q) that satisfies: B(n,q) = Sum_{k=0..n-1} C(n-1,k)*B(k,q)*q^k for n>0, with B(0,q) = 1.

Source: https://oeis.org/A126347
Credit: @Solfanbtc

`B(0, q) = 1` and `B(n, q) = Σ_{k=0}^{n-1} C(n-1, k) B(k, q) q^k` for `n > 0` (the q-Bell
polynomials; row `n` of the triangle lists the coefficients of `B(n, q)`, of degree `n(n-1)/2`).

Conjecture (M. Kurkov, Jul 06 2025, OEIS %F): `R(n, n)` is the `(n+1)`-th reversed row
polynomial, where `R(0, 0) = 1` and `R(n, k) = R(n-1, n-1) + x^n Σ_{j=0}^{k-1} R(n-1, j)` for
`0 ≤ k ≤ n`. Rows are counted from 0, as in the entry: `R(1, 1) = 1 + x` is row 2 reversed, and
`R(2, 2) = 1 + x + 2x² + x³` is row 3 (`1 + 2q + q² + q³`) reversed. So the claim is
`R(n, n) = reverse(B(n+1))` for all `n ≥ 0`. Here `Polynomial.reverse` reverses with respect to
the natural degree; the constant term of `B(n+1)` is 1, so this is the reversed row.
Checked in Python for `n ≤ 10`. `R(0, k)` for `k > 0` is not used by the recursion at `k ≤ n` and is set to 1.
-/

namespace OMA.S_oeis_a126347

open Polynomial

/-- The row polynomials `B(n, q)`. -/
noncomputable def B : ℕ → ℤ[X]
  | 0 => 1
  | n + 1 => ∑ k : Fin (n + 1), (n.choose k : ℤ[X]) * B k * X ^ (k : ℕ)

/-- Kurkov's `R(n, k)`. -/
noncomputable def R : ℕ → ℕ → ℤ[X]
  | 0, _ => 1
  | n + 1, k => R n n + X ^ (n + 1) * ∑ j ∈ Finset.range k, R n j

theorem main : ∀ n : ℕ, R n n = (B (n + 1)).reverse := by
  sorry

end OMA.S_oeis_a126347
