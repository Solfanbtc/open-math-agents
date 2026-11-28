import Mathlib

/-!
# A111338: Conjectured values of Cald's sequence A006509 after sorting and removal of duplicate zeros.

Source: https://oeis.org/A111338
Credit: @Solfanbtc

Cald's sequence A006509: `c(1) = 1`, and `c(n+1) = c(n) - prime(n)` if that value is positive and
new (not among `c(1..n)`), otherwise `c(n) + prime(n)` if that is new, otherwise `0`.
`hist n` is the list `[c(1), …, c(n+1)]`; `Nat.nth Nat.Prime n` is `prime(n+1)`.

A111338 lists, conjecturally, the range of A006509 in increasing order (duplicate zeros removed),
and its complement A111339 the numbers that never occur. The listed terms run up to `261`; the
conjecture, for every listed term, is that the range of A006509 below `262` is exactly this list
(`0, 1, 2, 3, 4, 6, 11, …, 215, 261`): each listed value occurs, and no other value `≤ 261` ever
occurs (e.g. `5, 7, 8, 9, 10` never do).
Checked with python: every listed value occurs among the first 198 terms, and no other value
`≤ 261` occurs among the first `3 · 10^6` terms.
-/

namespace OMA.S_oeis_a111338

/-- `hist n = [c(1), …, c(n+1)]`. -/
noncomputable def hist : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
    let l := hist n
    let x := l.getLastD 0
    let p := Nat.nth Nat.Prime n
    if p < x ∧ x - p ∉ l then l ++ [x - p]
    else if x + p ∉ l then l ++ [x + p] else l ++ [0]

/-- The range of A006509. -/
def range : Set ℕ := {v | ∃ n, v ∈ hist n}

/-- The terms of A111338. -/
def listed : Finset ℕ :=
  {0, 1, 2, 3, 4, 6, 11, 12, 15, 16, 18, 19, 24, 26, 29, 32, 34, 35, 36, 38, 44, 52, 56, 61, 62,
    63, 67, 68, 70, 71, 73, 76, 77, 80, 81, 83, 84, 85, 94, 98, 100, 106, 116, 122, 124, 136,
    138, 140, 142, 148, 162, 164, 166, 168, 170, 174, 185, 193, 199, 207, 209, 215, 261}

/-- Below `262`, the range of Cald's sequence is exactly the listed set. -/
theorem main : ∀ m : ℕ, m ≤ 261 → (m ∈ range ↔ m ∈ listed) := by
  sorry

end OMA.S_oeis_a111338
