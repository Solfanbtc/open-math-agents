import Mathlib

/-!
# A151366: Number of walks within N^2 (the first quadrant of Z^2) starting and ending at (0,0) and consisting of n steps taken from {(-1, 0),

Source: https://oeis.org/A151366
Credit: @Solfanbtc

`a(n)` is the number of walks of `n` steps from the step set
`{(-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0)}` that start and end at `(0, 0)` and stay in
the quadrant `ℕ²`. `walks m p` counts the walks of `m` steps from `(0, 0)` to `p` staying in the
quadrant (the entry's Mathematica recursion). Data: 1, 0, 2, 2, 12, 30, 130, 462, ...

Conjecture (R. J. Mathar, Jul 21 2017, OEIS A151366):
`(n+4)(n+3) a(n) - n(n-1) a(n-1) - 12(2n+1)(n-1) a(n-2) - 36(n-1)(n-2) a(n-3) = 0` for `n ≥ 3`
(the least `n` for which all terms are defined). Python3: it holds for all 29 listed terms;
`#eval` of `a` gives the first terms.
-/

namespace OMA.S_oeis_a151366

/-- The step set. -/
def steps : List (ℤ × ℤ) := [(-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0)]

/-- Walks of `m` steps from the origin to `p` inside the quadrant. -/
def walks : ℕ → ℤ × ℤ → ℕ
  | 0, p => if p = (0, 0) then 1 else 0
  | m + 1, p =>
      if 0 ≤ p.1 ∧ 0 ≤ p.2 then (steps.map fun s => walks m (p.1 - s.1, p.2 - s.2)).sum else 0

/-- A151366(n). -/
def a (n : ℕ) : ℕ := walks n (0, 0)

/-- Mathar's recurrence. -/
theorem main : ∀ n : ℕ, 3 ≤ n →
    ((n : ℤ) + 4) * (n + 3) * a n - n * (n - 1) * a (n - 1) - 12 * (2 * n + 1) * (n - 1) * a (n - 2)
      - 36 * (n - 1) * (n - 2) * a (n - 3) = 0 := by
  sorry

end OMA.S_oeis_a151366
