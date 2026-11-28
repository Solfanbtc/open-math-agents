import Mathlib

/-!
# A128378: Partial sums of A128379.

Source: https://oeis.org/A128378
Credit: @Solfanbtc

A000594 is Ramanujan's tau function, `Σ τ(n) q^n = q Π_{m ≥ 1} (1 - q^m)^24`. `A000012^k · A000594`
is the `k`-fold partial sum of `τ` (A000012 is the lower triangular all-ones matrix):
`S_0 = τ` and `S_{k+1}(n) = Σ_{j=1}^{n} S_k(j)`, for `n ≥ 1`. A128379 is `S_23` and A128378 is `S_24`;
they have zeros, `S_23(4) = 0` and `S_24(2) = 0`.

Conjecture (G. W. Adamson, OEIS %C, also in A128379): among the sequences `S_k`, `k = 1, 2, 3, ...`,
the ones with `k = 23` and `k = 24` are the only ones with zeros. Stated as: for `k ≥ 1`,
`S_k(n) = 0` for some `n ≥ 1` iff `k ∈ {23, 24}`. Checked in Python for `k < 80`, `n < 1500`.

In Lean, `τ(n) = [X^(n-1)] Π_{m=1}^{n} (1 - X^m)^24` for `n ≥ 1`, and truncating the product does
not change that coefficient.
-/

namespace OMA.S_oeis_a128378

open Polynomial

/-- Ramanujan's tau function A000594 (`τ(0) = 0`). -/
noncomputable def tau (n : ℕ) : ℤ :=
  if n = 0 then 0 else (∏ m ∈ Finset.range n, (1 - X ^ (m + 1) : ℤ[X]) ^ 24).coeff (n - 1)

/-- The `k`-fold partial sums `S_k(n) = (A000012^k · A000594)(n)`. -/
noncomputable def S : ℕ → ℕ → ℤ
  | 0, n => tau n
  | k + 1, n => ∑ j ∈ Finset.Icc 1 n, S k j

theorem main : ∀ k : ℕ, 1 ≤ k → ((∃ n : ℕ, 1 ≤ n ∧ S k n = 0) ↔ (k = 23 ∨ k = 24)) := by
  sorry

end OMA.S_oeis_a128378
