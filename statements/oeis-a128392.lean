import Mathlib

/-!
# A128392: A126988^12 * A000594.

Source: https://oeis.org/A128392
Credit: @Solfanbtc

A126988 is the lower triangular matrix with `T(n, k) = n/k` if `k ∣ n` and 0 otherwise.
Multiplying a sequence by it is the Dirichlet convolution with the identity `n ↦ n`
(A. Howroyd, OEIS %C). A000594 is Ramanujan's tau function, `Σ τ(n) q^n = q Π_{m ≥ 1} (1 - q^m)^24`.
Hence `A126988^k · A000594 = id^{*k} * τ`. A128392 is the case `k = 12`, which has zeros
(e.g. at `n = 2`: `τ(2) + 12·2 = 0`).

Conjecture (G. W. Adamson, OEIS %C): among the sequences `A126988^k · A000594`, `k` any positive
integer, A128392 is the only one with zeros. Stated as: for `k ≥ 1`, `id^{*k} * τ` vanishes at some
`n ≥ 1` iff `k = 12`. Checked in Python for `k ≤ 40`, `n < 600`: only `k = 12` has zeros.

In Lean, `τ(n) = [X^(n-1)] Π_{m=1}^{n} (1 - X^m)^24` for `n ≥ 1`. Truncating the product at
`m ≤ n` does not change that coefficient.
-/

namespace OMA.S_oeis_a128392

open Polynomial ArithmeticFunction

/-- Ramanujan's tau function A000594. -/
noncomputable def tau (n : ℕ) : ℤ :=
  if n = 0 then 0 else (∏ m ∈ Finset.range n, (1 - X ^ (m + 1) : ℤ[X]) ^ 24).coeff (n - 1)

/-- `τ` as an arithmetic function. -/
noncomputable def tauF : ArithmeticFunction ℤ := ⟨tau, by simp [tau]⟩

/-- `A126988^k · A000594 = id^{*k} * τ`. -/
noncomputable def f (k : ℕ) : ArithmeticFunction ℤ :=
  ((ArithmeticFunction.id : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) ^ k * tauF

theorem main : ∀ k : ℕ, 1 ≤ k → ((∃ n : ℕ, 1 ≤ n ∧ f k n = 0) ↔ k = 12) := by
  sorry

end OMA.S_oeis_a128392
