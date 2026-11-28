import Mathlib

/-!
# A113040: Number of solutions to +-p(1)+-p(2)+-...+-p(2n)=1 where p(i) is the i-th prime.

Source: https://oeis.org/A113040
Credit: @Solfanbtc

`a(n)` (offset 1) is the number of sign vectors `(e_1, ..., e_{2n}) ∈ {±1}^{2n}` with
`e_1 p(1) + ... + e_{2n} p(2n) = 1`, where `p(i)` is the `i`-th prime (`p(1) = 2`).
Sign vectors are maps `Fin (2n) → Bool` (`true` = `+1`), position `j` carrying `p(j+1)`.

Conjecture (Vaclav Kotesovec, Jun 05 2019): `lim_{n→∞} a(n)^(1/n) = 4`.
(The analogous conjecture for A022894 is stated in `statements/oeis-a022894.lean`; it concerns a
different equation, sum 0 with `2n+1` primes and the first sign fixed, so it does not imply
this one.)
-/

namespace OMA.S_oeis_a113040

open Filter Topology

/-- The `i`-th prime, `i ≥ 1`. -/
noncomputable def p (i : ℕ) : ℤ := (Nat.nth Nat.Prime (i - 1) : ℤ)

/-- `a(n)`: the number of sign choices with `±p(1) ± ... ± p(2n) = 1`. -/
noncomputable def a (n : ℕ) : ℕ :=
  (Finset.univ.filter fun e : Fin (2 * n) → Bool =>
    ∑ j : Fin (2 * n), (if e j then 1 else -1) * p (j + 1) = 1).card

/-- Kotesovec's conjecture: `a(n)^(1/n) → 4`. -/
theorem main : Tendsto (fun n : ℕ => (a n : ℝ) ^ ((1 : ℝ) / n)) atTop (𝓝 4) := by
  sorry

end OMA.S_oeis_a113040
