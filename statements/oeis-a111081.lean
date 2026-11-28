import Mathlib

/-!
# A111081: Successive generations of an alternating Kolakoski rule.

Source: https://oeis.org/A111081
Credit: @Solfanbtc

The strings (offset 1) start with `1`; the next string reads the current one as run lengths
(Kolakoski substitution): its `i`-th digit `d` gives a run of `d` equal letters, the letters of
consecutive runs alternating between 1 and 2, and the first run uses the letter 1 if the current
string ends with 2, the letter 2 if it ends with 1. So `1 → 2 → 11 → 21 → 221 → 22112 →
11221211 → ...` (`#eval` of `step` reproduces the 12 listed strings).

Conjecture (B. Cloitre, 2005, in the entry): the length `L(n)` of the `n`-th string is
asymptotic to `c (3/2)^n` for some `c`. A constant `c = 0` would not make `L(n) ~ c (3/2)^n`
meaningful, so `main` states: `L(n)/(3/2)^n` tends to a limit `c > 0`. python3 gives
`L(n)/(3/2)^n ≈ 0.43646` for `n = 40, ..., 43`.

This is a different iteration from the one of A001083 (`OMA.S_oeis_a001083`, fixed first letter
1), whose lengths differ (1, 2, 2, 3, 5, 7, ... there; 1, 1, 2, 2, 3, 5, 8, ... here).
-/

namespace OMA.S_oeis_a111081

open Filter Topology

/-- One generation: the `i`-th digit `d` of `s` (from 0) gives `d` copies of the starting letter
(`i` even) or of the other letter (`i` odd); the starting letter is 1 if `s` ends with 2, else 2. -/
def step (s : List ℕ) : List ℕ :=
  let st := if s.getLastD 0 = 2 then 1 else 2
  (List.range s.length).flatMap fun i =>
    List.replicate (s.getD i 0) (if i % 2 = 0 then st else 3 - st)

/-- The `n`-th string, `n ≥ 1`. -/
def gen (n : ℕ) : List ℕ := step^[n - 1] [1]

/-- Conjecture: `L(n) ~ c (3/2)^n` for a constant `c > 0`. -/
theorem main : ∃ c : ℝ, 0 < c ∧
    Tendsto (fun n : ℕ => ((gen n).length : ℝ) / (3 / 2 : ℝ) ^ n) atTop (𝓝 c) := by
  sorry

end OMA.S_oeis_a111081
