import Mathlib

/-!
# A129756: Repetitions of odd numbers four times.

Source: https://oeis.org/A129756
Credit: @Solfanbtc

`a(n) = 1 + 2 ⌊n/4⌋` (offset 0): 1, 1, 1, 1, 3, 3, 3, 3, 5, ...

Conjecture (M. Lagneau, 2013, in the entry): `a(n)` is the number of roots of
`P(x) = x^n - x^(n-1) - x^(n-2) - ... - x - 1` in the right half-plane.

Minimal fix: read with the same `n` on both sides it fails at the first values: for `n = 0`,
`P = 1` has no root while `a(0) = 1`, and for `n = 4`, `x^4 - x^3 - x^2 - x - 1` has a single
root with positive real part (≈ 1.9276; the others are ≈ -0.7748 and -0.0764 ± 0.8147i) while
`a(4) = 3`. python3 (numpy) shows the count for the degree-`m` polynomial
`P_m = x^m - x^(m-1) - ... - 1` is `1 + 2 ⌊(m-1)/4⌋ = a(m-1)` for `1 ≤ m ≤ 121`, i.e. the
conjecture holds with an index shift of one. `main` states this: `a(n)` is the number of roots
of `P_{n+1}` with positive real part (counted with multiplicity; no root lies on the imaginary
axis in the computed range).
-/

namespace OMA.S_oeis_a129756

open Polynomial

/-- `P_m = x^m - x^(m-1) - ... - x - 1` over `ℂ`. -/
noncomputable def P (m : ℕ) : ℂ[X] := X ^ m - ∑ k ∈ Finset.range m, X ^ k

/-- A129756(n) = 1 + 2 ⌊n/4⌋. -/
def a (n : ℕ) : ℕ := 1 + 2 * (n / 4)

/-- Lagneau's conjecture (with the index shift): `P_{n+1}` has `a(n)` roots with positive real
part. -/
theorem main : ∀ n : ℕ, ((P (n + 1)).roots.filter fun z => 0 < z.re).card = a n := by
  sorry

end OMA.S_oeis_a129756
