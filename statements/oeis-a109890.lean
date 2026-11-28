import Mathlib

/-!
# A109890: a(1)=1; for n>1, a(n) is the smallest number not already present which is a divisor or a multiple of a(1)+...+a(n-1).

Source: https://oeis.org/A109890
Credit: @Solfanbtc

`a(1) = 1`; for `n > 1`, with `s = a(1) + … + a(n-1)`, `a(n)` is the least positive integer
`m` not among `a(1), …, a(n-1)` with `m ∣ s` or `s ∣ m` (positive: otherwise `0`, a multiple of
every `s`, would qualify). Such `m` exist (the multiples of `s` are infinitely many), so the
`sInf` below is the least one. `terms n` is the list `[a(1), …, a(n+1)]`.
Checked with python: this reproduces every term of %S, %T, %U (`a(1..63)`).

Conjecture (in the entry): the sequence is a rearrangement of the positive integers, i.e.
`n ↦ a(n)` (`n ≥ 1`) is a bijection onto the positive integers. Injectivity holds by
construction; both halves are stated.
-/

namespace OMA.S_oeis_a109890

/-- The next term after the list `l` of terms so far. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ (m ∣ l.sum ∨ l.sum ∣ m)}

/-- `terms n = [a(1), …, a(n+1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => terms n ++ [next (terms n)]

/-- `a(n)` for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).getD (n - 1) 0

/-- `a` is a bijection from the positive integers onto the positive integers. -/
theorem main : (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a m = a n → m = n) ∧
    (∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m) := by
  sorry

end OMA.S_oeis_a109890
