import Mathlib

/-!
# A140103: Term-by-term sums of A140101 and A140100; also, equals the complement of A140102, which is the term-by-term differences of A140101 and A140100, where A140101 is the complement of A140100.

Source: https://oeis.org/A140103
Credit: @Solfanbtc

A140100/A140101 (the greedy queens problem): `Y(0) = 0`, `X(1) = 1`, `Y(1) = 2`; for `n > 1`,
`X(n)` is the least positive integer not yet used (among the earlier `X`'s and `Y`'s), and
`Y(n)` is the least integer `> X(n)`, not yet used, with `Y(n) - X(n)` not among the earlier
differences `Y(k) - X(k)` or sums `Y(k) + X(k)` (`1 ≤ k < n`). A140103(n) = `X(n) + Y(n)`:
3, 8, 12, 17, ...; A140102(n) = `Y(n) - X(n)`. (python3 reproduces the data of A140100,
A140101 and A140103.)

The tribonacci word `x` (A092782) is the fixed point of `1 → 12, 2 → 13, 3 → 1`; its prefix of
length `i` is that of `σ^i(1)`. A003145(n) is the position (from 1) of the `n`-th letter 2.

The entry records two claims, both now theorems (Dekking et al., cited in the entry; for the
second see also A140102):
1. (M. Dekking, N. J. A. Sloane) A140103(n) = A003145(n) + n;
2. A140103(n)/A140102(n) → `t^2`, `t` the tribonacci constant (`t^3 = 1 + t + t^2`, `t > 1`).
python3: (1) holds for `n ≤ 20000`, and the ratio at `n = 20000` is 3.38291 (`t^2 = 3.38298`).
-/

namespace OMA.S_oeis_a140103

open Filter Topology

/-- `(X(1..n), Y(0..n))` for `n ≥ 1`. -/
def state : ℕ → List ℕ × List ℕ
  | 0 => ([], [0])
  | 1 => ([1], [0, 2])
  | n + 2 =>
    let s := state (n + 1)
    let xs := s.1
    let ys := s.2
    let used := xs ++ ys
    let x := ((List.range (used.length + 2)).filter fun m => 0 < m && !used.contains m).headD 0
    let ds := List.zipWith (fun y x => y - x) ys.tail xs
    let ss := List.zipWith (fun y x => y + x) ys.tail xs
    let y := ((List.range (x + used.length + 2 * xs.length + 3)).filter fun m =>
      x < m && !used.contains m && !ds.contains (m - x) && !ss.contains (m - x)).headD 0
    (xs ++ [x], ys ++ [y])

/-- `X(n)` = A140100(n), `n ≥ 1`. -/
def X (n : ℕ) : ℕ := (state n).1.getD (n - 1) 0

/-- `Y(n)` = A140101(n). -/
def Y (n : ℕ) : ℕ := (state n).2.getD n 0

/-- The tribonacci morphism. -/
def σ (w : List ℕ) : List ℕ := w.flatMap fun c => if c = 1 then [1, 2] else if c = 2 then [1, 3] else [1]

/-- The `i`-th letter (from 1) of the tribonacci word. -/
def word (i : ℕ) : ℕ := (σ^[i] [1]).getD (i - 1) 0

/-- A003145(n): the position of the `n`-th letter 2 in the tribonacci word. -/
noncomputable def A003145 (n : ℕ) : ℕ := Nat.nth (fun i => 1 ≤ i ∧ word i = 2) (n - 1)

/-- The two (now proved) claims of the entry. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → X n + Y n = A003145 n + n) ∧
    ∃ t : ℝ, 1 < t ∧ t ^ 3 = 1 + t + t ^ 2 ∧
      Tendsto (fun n : ℕ => ((X n + Y n : ℕ) : ℝ) / ((Y n - X n : ℕ) : ℝ)) atTop (𝓝 (t ^ 2)) := by
  sorry

end OMA.S_oeis_a140103
