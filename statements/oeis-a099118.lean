import Mathlib

/-!
# A099118: Conjectured number of times that S(k+n) = S(k), where S is the Kempner function A002034.

Source: https://oeis.org/A099118
Credit: @Solfanbtc

`S(k)` (Kempner function A002034) is the least positive integer `m` with `k ∣ m!`
(`S(1) = 1`). `a(n)` is the conjectured number of `k ≥ 1` with `S(k + n) = S(k)` (as in the
entry's Mathematica program, which compares `S(i)` and `S(i - n)` for `i ≥ n + 1`); the listed
values were obtained by testing `k ≤ 10^8`.

Conjecture (the entry): for `n = 1, …, 22` the number of `k ≥ 1` with `S(k + n) = S(k)` is
exactly the listed `a(n)` = 0, 1, 2, 2, 3, 0, 9, 3, 2, 5, 18, 2, 28, 9, 2, 1, 53, 2, 79, 5,
10, 23 (in particular there are only finitely many such `k`). The case `n = 1` is Tutescu's
conjecture: `S(k) ≠ S(k + 1)` for all `k`.
Counts use `Set.encard` (so an infinite set does not count as `0`).
Checked with python3: counting over `1 ≤ k ≤ 10^6` gives exactly the listed values.
-/

namespace OMA.S_oeis_a099118

/-- Kempner function: least `m ≥ 1` with `k ∣ m!`. -/
noncomputable def S (k : ℕ) : ℕ := sInf {m : ℕ | 0 < m ∧ k ∣ m.factorial}

/-- The listed terms `a(1), …, a(22)`. -/
def a : List ℕ := [0, 1, 2, 2, 3, 0, 9, 3, 2, 5, 18, 2, 28, 9, 2, 1, 53, 2, 79, 5, 10, 23]

/-- For `1 ≤ n ≤ 22`, exactly `a(n)` values `k ≥ 1` satisfy `S(k + n) = S(k)`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → n ≤ 22 →
    {k : ℕ | 1 ≤ k ∧ S (k + n) = S k}.encard = (a.getD (n - 1) 0 : ℕ∞) := by
  sorry

end OMA.S_oeis_a099118
