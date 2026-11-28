import Mathlib

/-!
# A132991: Retrograde trajectory of 11 under map n -> A132988(n).

Source: https://oeis.org/A132991
Credit: @Solfanbtc

A132988: `f(n)` (`n ≥ 1`) is the least positive `k`, not among `f(1), …, f(n-1)`, that divides
`prime(n) + 1` (`prime(n) = Nat.nth Nat.Prime (n - 1)`); `vals n = [f(1), …, f(n+1)]`. The entry of
A132988 states that `f` is a permutation of the positive integers. The retrograde trajectory of
`11` is `a(0) = 11`, `a(k+1)` = the (least) `m ≥ 1` with `f(m) = a(k)` (e.g. `f(14) = 11`, so
`a(1) = 14`). Checked with python: this reproduces every term of %S, and the first 50 terms are
distinct.

Conjecture (in the entry): the sequence is not periodic, i.e. `k ↦ a(k)` is injective (`11` lies
on no finite cycle of `f`; the known cycles are listed in A132988).
-/

namespace OMA.S_oeis_a132991

/-- `vals n = [f(1), …, f(n+1)]` for A132988. -/
noncomputable def vals : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
    vals n ++ [sInf {k : ℕ | 0 < k ∧ k ∣ Nat.nth Nat.Prime (n + 1) + 1 ∧ k ∉ vals n}]

/-- A132988 (`f 0 = 0`, unused). -/
noncomputable def f (n : ℕ) : ℕ := if n = 0 then 0 else (vals (n - 1)).getD (n - 1) 0

/-- The retrograde trajectory of `11` under `f`. -/
noncomputable def a : ℕ → ℕ
  | 0 => 11
  | k + 1 => sInf {m : ℕ | 1 ≤ m ∧ f m = a k}

/-- The retrograde trajectory of `11` is not periodic. -/
theorem main : Function.Injective a := by
  sorry

end OMA.S_oeis_a132991
