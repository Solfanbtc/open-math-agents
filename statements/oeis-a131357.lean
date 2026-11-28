import Mathlib

/-!
# A131357: a(1) = 1, a(2) = 2; for n > 1, a(n) = sum of the next two smallest integers > a(n-1) which are coprime to the sum s = a(1) + ... + a(n-1).

Source: https://oeis.org/A131357
Credit: @Solfanbtc

`a(1) = 1`, `a(2) = 2`. For `n ≥ 3`, let `s = a(1) + ... + a(n-1)`. Then `a(n) = x + y`, where
`x < y` are the two smallest integers `> a(n-1)` coprime to `s` (the PARI program). E.g.
`a(3) = 4 + 5`, `a(4) = 11 + 13`. Data: 1, 2, 9, 24, 54, 120, 248, ...

Conjecture (P. Hadjicostas, Jun 23 2019, OEIS %F): `a(n) ~ 2^(n+1) · 0.9873393997556885598467...`
(constant evaluated from the b-file). The constant is only known numerically. We state that
`a(n)/2^(n+1)` converges to a limit `C` that agrees with the quoted digits:
`|C - 0.9873393997556885598467| < 10^(-21)`. In Python, `a(120)/2^121 = 0.98733939975568855984671756...`.

The searches for `x` and `y` are bounded. Any `s` consecutive integers contain one coprime to
`s`, so `a(n-1)+1, ..., a(n-1)+2s` contain at least two. Searching offsets `1, ..., 2s+2` past
`a(n-1)` therefore suffices. Checked in Lean (`decide`): `a(1..12)` match the data.
-/

namespace OMA.S_oeis_a131357

/-- The two smallest integers `> last` coprime to `s`, summed. -/
def next (last s : ℕ) : ℕ :=
  let c := (List.range (2 * s + 3)).filter (fun i => 0 < i ∧ Nat.Coprime (last + i) s)
  (last + c.getD 0 0) + (last + c.getD 1 0)

/-- `terms k = [a(k+2), ..., a(1)]`, most recent first. -/
def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 =>
    let l := terms k
    next (l.headD 0) l.sum :: l

/-- A131357(n) for `n ≥ 1`. -/
def a (n : ℕ) : ℕ := if n = 1 then 1 else (terms (n - 2)).headD 0

theorem main : ∃ C : ℝ, |C - 0.9873393997556885598467| < 10 ^ (-21 : ℤ) ∧
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / 2 ^ (n + 1)) Filter.atTop (nhds C) := by
  sorry

end OMA.S_oeis_a131357
