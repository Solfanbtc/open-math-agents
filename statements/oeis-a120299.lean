import Mathlib

/-!
# A120299: Largest prime factor of Stirling numbers of first kind s(n,2) = A000254(n).

Source: https://oeis.org/A120299
Credit: @Solfanbtc

The programs compute, for `n ≥ 2` (offset 2), `a(n) = gpf(n! · H(n))`, with `H(n) = Σ_{i=1}^n 1/i`
and `gpf` the greatest prime factor (A006530). `n! H(n) = Σ_{i=1}^n n!/i = |s(n+1, 2)|`; the
Mathematica %F program uses `Sum[1/i]/Product[1/i]`, and H. Dale's uses `StirlingS1[Range[3,40],2]`,
so the name's `s(n,2)` is shifted by one. E.g. `a(2) = gpf(3) = 3`, `a(4) = gpf(50) = 5`.
A096617(n) is the numerator of `n · H(n)`, a reduced variant of `n! H(n)`.

Conjecture (M. F. Hasler, Jul 04 2019, OEIS %F): `a(n) = gpf(A096617(n))` (true if this gpf is
always `> n`). Stated for every `n ≥ 2`. Checked in Python for `2 ≤ n ≤ 25` against the data. In Lean (`decide`), `gpf (factHarm n)`
for `n = 2..7` and `A096617 1..6` match the data of A120299 and A096617.
-/

namespace OMA.S_oeis_a120299

/-- The greatest prime factor (0 for `x ≤ 1`). -/
def gpf (x : ℕ) : ℕ := x.primeFactors.sup id

/-- `n! H(n) = Σ_{i=1}^n n!/i`. -/
def factHarm (n : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 n, n.factorial / i

/-- A096617(n): the numerator of `n · H(n)`. -/
def A096617 (n : ℕ) : ℕ := ((n : ℚ) * ∑ i ∈ Finset.Icc 1 n, (1 : ℚ) / i).num.natAbs

theorem main : ∀ n : ℕ, 2 ≤ n → gpf (factHarm n) = gpf (A096617 n) := by
  sorry

end OMA.S_oeis_a120299
