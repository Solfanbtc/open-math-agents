import Mathlib

/-!
# A097563: Least integer that can be written as a sum of zero or more distinct squares in exactly n ways, or -1 if no such number exists.

Source: https://oeis.org/A097563
Credit: @Solfanbtc

`q(m)` (A033461) is the number of sets of distinct positive integers whose squares sum to `m`
(the empty set for `m = 0`; 0 is not used as a square, which matches the data: `a(1) = 0`).
`a(n)` (offset 0) is the least `m` with `q(m) = n`, or `-1` if there is none:
2, 0, 25, 50, 65, 94, ... (python3 reproduces the 54 listed terms).

Conjecture (C. R. Greathouse IV, 2015, in the entry): "for n > 34189857569982621, this sequence
is the integers > 37163, in order, interspersed with -1s", with `N₀ = 34189857569982621`.

Minimal fix: as written it fails at the value 37163 itself. python3 (exact counts up to
`m = 60000`): `N₀ = q(37161)`, `q(37162) = 34189849328826518 < N₀`, and
`q(37163) = 34194598301334385 > N₀`, so `a(q(37163)) = 37163` (no smaller `m` has
`q(m) > N₀`) is a term with index `> N₀` that is not `> 37163`. `q` is strictly increasing on
`[37162, 60000]`, and every `m ≤ 37162` has `q(m) ≤ N₀`, so the evidence supports the claim with
"the integers ≥ 37163", which is what `main` states: for `n > N₀`, every term other than `-1` is
`≥ 37163`, every integer `≥ 37163` occurs, and the terms other than `-1` increase with `n`.
(The entry's remark that `a(n) = -1` for almost all `n` is not part of the conjecture.)
-/

namespace OMA.S_oeis_a097563

/-- `q(m)`: the number of sets of distinct positive integers whose squares sum to `m`. -/
def q (m : ℕ) : ℕ :=
  ((Finset.Icc 1 m).powerset.filter fun s => ∑ k ∈ s, k ^ 2 = m).card

/-- A097563(n): the least `m` with `q(m) = n`, or `-1`. -/
noncomputable def a (n : ℕ) : ℤ := by
  classical exact if ∃ m : ℕ, q m = n then ((sInf {m : ℕ | q m = n} : ℕ) : ℤ) else -1

/-- The threshold `N₀` of the conjecture. -/
def N₀ : ℕ := 34189857569982621

/-- Greathouse's conjecture (with "≥ 37163"): beyond `N₀`, the terms other than `-1` are the
integers `≥ 37163`, in increasing order. -/
theorem main :
    (∀ n : ℕ, N₀ < n → a n = -1 ∨ 37163 ≤ a n) ∧
    (∀ m : ℕ, 37163 ≤ m → ∃ n : ℕ, N₀ < n ∧ a n = m) ∧
    (∀ n₁ n₂ : ℕ, N₀ < n₁ → n₁ < n₂ → a n₁ ≠ -1 → a n₂ ≠ -1 → a n₁ < a n₂) := by
  sorry

end OMA.S_oeis_a097563
