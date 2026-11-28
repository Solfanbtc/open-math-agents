import Mathlib

/-!
# A115060: Maximum peak of aliquot sequence starting at n.

Source: https://oeis.org/A115060
Credit: @Solfanbtc

The aliquot sequence of `n` iterates `s(m) = σ(m) - m`, the sum of the proper divisors of `m`
(`s(1) = 0`, and `s(0) = 0` here, so a sequence reaching `1` then stays at `0`). `a(n)` is the
largest term of the aliquot sequence starting at `n`; e.g. `24 → 36 → 55 → 17 → 1`, `a(24) = 55`.
Checked with python: this reproduces every term of %S (`a(1..26)`).

The sequence is well defined exactly when every aliquot sequence is bounded. The entry recalls
Catalan's conjecture (Catalan–Dickson): every aliquot sequence ends in a prime followed by `1`, a
perfect number, an amicable ("friendly") pair or an aliquot cycle, i.e. it is eventually periodic
(for a sequence reaching `1`, the period is the fixed point `0`). This is stated in `main`.
The entry also notes that some sequences "seem to be open ended", e.g. the one starting at 276
(the opposite expectation, of Guy and Selfridge); `main` is Catalan's conjecture as recalled.
-/

namespace OMA.S_oeis_a115060

/-- The aliquot map `s(m) = σ(m) - m`. -/
def s (m : ℕ) : ℕ := ∑ d ∈ m.properDivisors, d

/-- Catalan's conjecture: every aliquot sequence is eventually periodic. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k p : ℕ, 0 < p ∧ s^[k + p] n = s^[k] n := by
  sorry

end OMA.S_oeis_a115060
