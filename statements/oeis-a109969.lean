import Mathlib

/-!
# A109969: First differences of A109968.

Source: https://oeis.org/A109969
Credit: @Solfanbtc

A109968(n) (offset 0) is the number of partitions of `n` into decimal repdigits (`d·(10^k - 1)/9`,
`1 ≤ d ≤ 9`, `k ≥ 1`) of distinct digits: no two parts use the same digit (so there are at most 9
parts). The digit of a repdigit part `m` is `m % 10`. Example: A109968(60) = 38.
A109969(n) = A109968(n+1) - A109968(n) (`n ≥ 1`).
Checked with python: this gives A109968(0..25) and every term of %S, %T, %U of A109969.

Conjecture (Reinhard Zumkeller, in the entry): A109969 is bounded.
-/

namespace OMA.S_oeis_a109969

/-- Decimal repdigits `d d … d` (`k ≥ 1` digits `d`, `1 ≤ d ≤ 9`). -/
def IsRepdigit (m : ℕ) : Prop :=
  ∃ d k : ℕ, 1 ≤ d ∧ d ≤ 9 ∧ 1 ≤ k ∧ m = d * ((10 ^ k - 1) / 9)

/-- A109968: partitions of `n` into repdigits with pairwise distinct digits. -/
noncomputable def A109968 (n : ℕ) : ℕ :=
  {p : Nat.Partition n | (∀ m ∈ p.parts, IsRepdigit m) ∧ (p.parts.map (· % 10)).Nodup}.ncard

/-- The first differences of A109968 are bounded. -/
theorem main : ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
    |((A109968 (n + 1) : ℤ) - A109968 n)| ≤ C := by
  sorry

end OMA.S_oeis_a109969
