import Mathlib

/-!
# A117149: Trajectory of 4 under map k -> A094077(k).

Source: https://oeis.org/A117149
Credit: @Solfanbtc

A094077: `f(1) = 1`, and for `n > 1`, `f(n) = f(n-1) + n` if `n` is even, and `f(n)` is the
least positive integer not among `f(1), …, f(n-1)` if `n` is odd. `vals n` is the list
`[f(1), …, f(n+1)]`. (Its bisections are the Beatty sequences `⌊m√2⌋` and `⌊m(2+√2)⌋`, A001951 and
A001952, and `f` is a permutation of the positive integers.) A117149 is the trajectory
`4, f(4), f(f(4)), …`. Checked with python: this reproduces every term of %S, %T, %U.

Conjecture (Klaus Brockhaus, in the entry): the sequence is not periodic, i.e. the trajectory of
`4` never repeats a value (`4` lies on no finite cycle of the permutation; the known finite cycles
are `(1)`, `(2, 3)` and `(14, 23, 16, 27, 19)`, none other with terms `< 500000`).
Stated as: `k ↦ f^[k](4)` is injective.
-/

namespace OMA.S_oeis_a117149

/-- `vals n = [f(1), …, f(n+1)]` for A094077. -/
noncomputable def vals : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
    let l := vals n
    if Even (n + 2) then l ++ [l.getLastD 0 + (n + 2)]
    else l ++ [sInf {m : ℕ | 0 < m ∧ m ∉ l}]

/-- A094077 (`f 0 = 0`, unused). -/
noncomputable def f (n : ℕ) : ℕ := if n = 0 then 0 else (vals (n - 1)).getD (n - 1) 0

/-- The trajectory of `4` under `f` never repeats. -/
theorem main : Function.Injective (fun k : ℕ => f^[k] 4) := by
  sorry

end OMA.S_oeis_a117149
