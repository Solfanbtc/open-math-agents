import Mathlib

/-!
# A117964: a(n) = A117963(n) mod 2.

Source: https://oeis.org/A117964
Credit: @Solfanbtc

`A117963(n) = Σ_{k=0}^{⌊n/2⌋} L(C(n-k, k) / 3)`, with `L(j/3)` the Legendre symbol modulo 3
(0 when `3 ∣ j`), and `a(n) = A117963(n) mod 2` (offset 0). A081601 is the set of `m ≥ 0` such
that 3 does not divide `Σ_{k=0}^{m} C(2k, k)` (A006134): 0, 3, 9, 12, 27, ...

Conjecture (A. Karttunen, Jan 01 2023, OEIS %F): `a(2·A081601(n)) = a(1 + 2·A081601(n)) = 1`,
and these two formulas together give the positions of all 1's. So for every `n ≥ 0`,
`a(n) = 1` iff `n = 2m` or `n = 2m + 1` for some `m ∈ A081601`, i.e. iff `⌊n/2⌋ ∈ A081601`.
Checked in Python for `n < 3000`; `A117963(0..11)` below was verified in Lean (`decide`)
against the data.
-/

namespace OMA.S_oeis_a117964

/-- A117963(n). The Jacobi symbol `J(j | 3)` is the Legendre symbol modulo the prime 3. -/
def A117963 (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n / 2 + 1), jacobiSym ((n - k).choose k : ℤ) 3

/-- A117964(n) = A117963(n) mod 2. -/
def a (n : ℕ) : ℤ := A117963 n % 2

/-- `m ∈ A081601`: 3 does not divide `Σ_{k=0}^{m} C(2k, k)`. -/
def InA081601 (m : ℕ) : Prop := ¬ 3 ∣ ∑ k ∈ Finset.range (m + 1), (2 * k).choose k

theorem main : ∀ n : ℕ, a n = 1 ↔ InA081601 (n / 2) := by
  sorry

end OMA.S_oeis_a117964
