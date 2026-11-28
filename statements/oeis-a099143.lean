import Mathlib

/-!
# A099143: Least k such that S(k) = S(k+n), or 0 if there is no k, where S is the Kempner function A002034.

Source: https://oeis.org/A099143
Credit: @Solfanbtc

`S(n)` (A002034, Kempner / Smarandache function) is the least `m > 0` with `n ∣ m!`
(`S(1) = 1`). `a(n)` is the least `k ≥ 1` with `S(k) = S(k + n)`, or `0` if there is none.

The entry records these conjectures, all stated in `main`:
1. Tutescu's conjecture (L. Tutescu, 1996; the case `n = 1`): `S(k) ≠ S(k + 1)` for every `k ≥ 1`;
2. `S(k) ≠ S(k + 6)` for every `k ≥ 1` (the case `n = 6`);
3. "`a(n) ≤ n` except for `n = 1, 2, 6, 24, 48, 120, 240, 720` (A099144)". Taken literally this
   fails at `n = 1` and `n = 6`, where `a(n) = 0 ≤ n`; the intended meaning, the definition of
   A099144 ("`S(k) = S(n + k)` has no solution with `k ≤ n`", no other `n < 10^6`), is stated:
   for `n ≥ 1`, some `k` with `1 ≤ k ≤ n` has `S(k) = S(k + n)` iff `n` is not in that list.

The entry also says "for odd prime `p`, `a(p) = p`"; this is not stated, since the entry's own
data refutes it: `a(29) = 16` (`S(16) = S(45) = 6`), and likewise `p = 71, 181, 269, …`.

Checked with python: 1 and 2 hold for `k < 2 · 10^5`; 3 holds for `n < 3000`; and the
definition reproduces every term of %S, %T, %U (`a(1..78)`, searching `k < 2 · 10^5`).
-/

namespace OMA.S_oeis_a099143

/-- The Kempner function A002034: the least `m > 0` with `n ∣ m!`. -/
noncomputable def S (n : ℕ) : ℕ := sInf {m : ℕ | 0 < m ∧ n ∣ m.factorial}

/-- The exceptions A099144. -/
def exceptions : Finset ℕ := {1, 2, 6, 24, 48, 120, 240, 720}

/-- Tutescu's conjecture, the case `n = 6`, and the exceptional set A099144. -/
theorem main :
    (∀ k : ℕ, 1 ≤ k → S k ≠ S (k + 1)) ∧
    (∀ k : ℕ, 1 ≤ k → S k ≠ S (k + 6)) ∧
    (∀ n : ℕ, 1 ≤ n → ((∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ S k = S (k + n)) ↔ n ∉ exceptions)) := by
  sorry

end OMA.S_oeis_a099143
