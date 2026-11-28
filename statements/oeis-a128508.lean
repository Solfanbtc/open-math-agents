import Mathlib

/-!
# A128508: Number of partitions p of n such that max(p) - min(p) = 3.

Source: https://oeis.org/A128508
Credit: @Solfanbtc

`a(n)` (offset 0) counts the partitions of `n` whose largest part exceeds the smallest by exactly
`3` (some part `m` with `m + 3` also a part and all parts in `[m, m + 3]`).
Checked with python: this reproduces every term of %S, %T, %U (`a(0..57)`), and the conjectured
recurrence below holds for all `n ≤ 400`.

Conjecture (in the entry): `a(1) = 0` and, for `n > 1`, `a(n+1) = a(n) + d(n)`, where
`d(1..5) = 0, 0, 0, 1, 0` and, for `n > 5`, `d(n) = d(n-2) + 1` if `n ≡ 0, 4 (mod 6)`,
`d(n) = d(n-2)` if `n ≡ 1, 3 (mod 6)`, `d(n) = d(n-2) + 2⌊n/6⌋` if `n ≡ 2 (mod 6)`, and
`d(n) = d(n-5)` if `n ≡ 5 (mod 6)`. These rules determine `d` on `n ≥ 1` (`IsD`); `main`
quantifies over every such `d`. (Generating functions for partitions with a fixed difference
between largest and smallest parts were studied by Andrews, Beck and Robbins, Proc. AMS 2015.)
-/

namespace OMA.S_oeis_a128508

/-- The partition has largest part minus smallest part equal to `3`. -/
def Spread3 {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∃ m ∈ p.parts, m + 3 ∈ p.parts ∧ ∀ x ∈ p.parts, m ≤ x ∧ x ≤ m + 3

/-- A128508. -/
noncomputable def a (n : ℕ) : ℕ := {p : Nat.Partition n | Spread3 p}.ncard

/-- The rules defining `d`. -/
def IsD (d : ℕ → ℕ) : Prop :=
  d 1 = 0 ∧ d 2 = 0 ∧ d 3 = 0 ∧ d 4 = 1 ∧ d 5 = 0 ∧
    ∀ n : ℕ, 5 < n →
      ((n % 6 = 0 ∨ n % 6 = 4) → d n = d (n - 2) + 1) ∧
      ((n % 6 = 1 ∨ n % 6 = 3) → d n = d (n - 2)) ∧
      (n % 6 = 2 → d n = d (n - 2) + 2 * (n / 6)) ∧
      (n % 6 = 5 → d n = d (n - 5))

/-- The conjectured recurrence for A128508. -/
theorem main : ∀ d : ℕ → ℕ, IsD d → a 1 = 0 ∧ ∀ n : ℕ, 1 < n → a (n + 1) = a n + d n := by
  sorry

end OMA.S_oeis_a128508
