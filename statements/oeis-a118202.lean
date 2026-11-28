import Mathlib

/-!
# A118202: Inverse of A118201, or -1 if n does not occur in A118201.

Source: https://oeis.org/A118202
Credit: @Solfanbtc

A118201: `b(0) = 0`; `b(n+1) = b(n) - d` or `b(n) + d`, where `d` is the least positive integer
that is not a previous difference `|b(m+1) - b(m)|` (`m < n`) and for which `b(n) - d > 0` is not
yet a term, or `b(n) + d` is not yet a term; if both are possible, `b(n) - d` is chosen (formula
and programs of A118201). `hist n` is the pair (terms `[b(0), …, b(n)]`, differences used so far).
A118202(m) is the index of `m` in A118201, or `-1` if `m` never occurs.
Checked with python: this reproduces every term of %S, %T, %U of A118201 and of A118202.

Conjecture (Franklin T. Adams-Watters, in the entry): `a(m)` is never `-1`, i.e. every
nonnegative integer occurs in A118201 (the conjecture also stated in A118201).
-/

namespace OMA.S_oeis_a118202

/-- The least admissible difference after the terms `l` (last term `x`) and differences `D`. -/
noncomputable def nextDiff (l D : List ℕ) : ℕ :=
  sInf {d : ℕ | 0 < d ∧ d ∉ D ∧
    ((d < l.getLastD 0 ∧ l.getLastD 0 - d ∉ l) ∨ l.getLastD 0 + d ∉ l)}

/-- `hist n = ([b(0), …, b(n)], differences used)`. -/
noncomputable def hist : ℕ → List ℕ × List ℕ
  | 0 => ([0], [])
  | n + 1 =>
    let l := (hist n).1
    let D := (hist n).2
    let x := l.getLastD 0
    let d := nextDiff l D
    (l ++ [if d < x ∧ x - d ∉ l then x - d else x + d], D ++ [d])

/-- Every nonnegative integer occurs in A118201. -/
theorem main : ∀ m : ℕ, ∃ n : ℕ, m ∈ (hist n).1 := by
  sorry

end OMA.S_oeis_a118202
