import Mathlib

/-!
# A128381: A007318^24 * A000594.

Source: https://oeis.org/A128381
Credit: @Solfanbtc

`τ` is Ramanujan's tau function A000594: `∑ τ(n) x^n = x ∏_{m ≥ 1} (1 - x^m)^24`; `τ(n)` is the
coefficient of `x^n` in the polynomial `x ∏_{m=1}^{n} (1 - x^m)^24` (the factors with `m > n`
do not change it). Applying the binomial transform `k` times to `(τ(1), τ(2), ...)` (offset 0,
i.e. multiplying by the `k`-th power of Pascal's triangle A007318, whose entries are
`C(n, j) k^(n-j)`) gives `b_k(n) = ∑_{j=0}^{n} C(n, j) k^(n-j) τ(j+1)`. A128381 is `b_24`:
1, 0, -324, -10976, ... and `b_6` is 1, -18, 0, 688, 4494, 5508, ... (python3 reproduces both).

Conjecture (G. W. Adamson, in the entry): among the sequences `b_k`, `k = 1, 2, 3, ...`, only
`k = 6` and `k = 24` contain a zero. `main` states it as written: for `k ≥ 1`, some term of
`b_k` is 0 iff `k = 6` or `k = 24`.

Remark: as stated, the conjecture appears to be false. `b_k(2) = k^2 - 48k + 252 = (k - 6)(k - 42)`,
so `b_42(2) = 0` as well (python3: `b_42` begins 1, 18, 0, -22640, ...; for `1 ≤ k ≤ 300` and
`n < 130`, the only `k` with a zero term are 6, 24 and 42).
-/

namespace OMA.S_oeis_a128381

open Polynomial

/-- Ramanujan's tau function, `τ(n)` for `n ≥ 1`. -/
noncomputable def τ (n : ℕ) : ℤ :=
  (X * ∏ m ∈ Finset.Icc 1 n, (1 - X ^ m : ℤ[X]) ^ 24).coeff n

/-- The `k`-fold binomial transform of `(τ(1), τ(2), ...)`. -/
noncomputable def b (k n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℤ) * (k : ℤ) ^ (n - j) * τ (j + 1)

/-- Adamson's conjecture: `b_k` has a zero term only for `k = 6` and `k = 24`. -/
theorem main : ∀ k : ℕ, 1 ≤ k → ((∃ n : ℕ, b k n = 0) ↔ (k = 6 ∨ k = 24)) := by
  sorry

end OMA.S_oeis_a128381
