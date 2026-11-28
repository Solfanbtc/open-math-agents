import Mathlib

/-!
# A123737: Partial sums of (-1)^floor(n*sqrt(2)).

Source: https://oeis.org/A123737
Credit: @Solfanbtc

`s(m) = Sum_{i=1..m} (-1)^floor(i*sqrt(2))` (offset 1). `floor(i*sqrt(2)) = Nat.sqrt (2 i^2)`
exactly, which is used below.
A001108: `c(0) = 0`, `c(1) = 1`, `c(k) = 6 c(k-1) - c(k-2) + 2`.

Conjecture (Vaclav Kotesovec, Jun 02 2015): A001652(n) is the index of the first occurrence of
`n` in A123737, and A001108(n) is the index of the first occurrence of `-n`.

The first half (A001652, positive values) is already stated in `statements/oeis-a001652.lean`.
This file states the second half: for every `n ≥ 1`, the least `m ≥ 1` with `s(m) = -n` is
`A001108(n)`. (`n ≥ 1` is intended: `A001108(0) = 0` is not an index of the sequence.)
A python check confirms it for `1 ≤ n ≤ 10` (indices up to `1.2 * 10^7`).
-/

namespace OMA.S_oeis_a123737

/-- `s m = Sum_{i=1..m} (-1)^floor(i*sqrt 2)`. -/
def s (m : ℕ) : ℤ := ∑ i ∈ Finset.Icc 1 m, (-1 : ℤ) ^ Nat.sqrt (2 * i ^ 2)

/-- A001108. -/
def c : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | (k + 2) => 6 * c (k + 1) - c k + 2

/-- Kotesovec's conjecture, negative values: for `n ≥ 1`, `-n` first occurs in A123737 at
index `A001108(n)`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → IsLeast {m : ℕ | 1 ≤ m ∧ s m = -(n : ℤ)} (c n) := by
  sorry

end OMA.S_oeis_a123737
