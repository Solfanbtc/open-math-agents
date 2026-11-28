import Mathlib

/-!
# A127054: Rectangular table, read by antidiagonals, defined by the following rule: start with all 1's in row zero; from then on, row n+1 equals the partial sums of row n excluding terms in columns k = m*(m+1)/2 (m>=1).

Source: https://oeis.org/A127054
Credit: @Solfanbtc

`T(0, k) = 1`. Row `n+1` is the sequence of partial sums of row `n` with the entries in columns
`1, 3, 6, 10, ...` (triangular numbers `m(m+1)/2`, `m ≥ 1`) removed. If `c_0 < c_1 < ...` are
the remaining columns `0, 2, 4, 5, 7, 8, 9, 11, ...`, then
`T(n+1, k) = Σ_{j=0}^{k} T(n, c_j)`, as in the PARI program. E.g. row 3 is 1, 10, 33, 65, 119, ...

A396981: `B(0, k) = 1`, `B(n, 0) = 0` for `n > 0`, and otherwise
`B(n, k) = B(n, k - s) + (n + s - 1) B(n-1, k)` with `s = A002024(k) = ⌊(√(8k) + 1)/2⌋`
(the Maple, Mathematica and Python programs).

Conjecture (M. Kurkov, Jun 12 2026, OEIS %F): `T(n, k) = T(n-1, k) + B(n, k)` for `n ≥ 1`,
`k ≥ 0`. Checked in Python for `n ≤ 8`, `k < 60`.

`c_j` is computed by searching `List.range (2j + 3)`. Among `0, ..., 2j+2` at most
`√(4j+4) ≤ j + 2` columns are excluded, so at least `j + 1` columns remain. Evaluated in Lean: `col 0..11`, row 3 of `T`
(1, 10, 33, 65, 119, 186, 267, 380), and rows 2 and 3 of `B` match the entries.
-/

namespace OMA.S_oeis_a127054

/-- Column `c` is excluded: `c = m(m+1)/2` for some `m ≥ 1`. -/
def Excluded (c : ℕ) : Prop := ∃ m ∈ Finset.Icc 1 c, c = m * (m + 1) / 2

instance : DecidablePred Excluded := fun c => by unfold Excluded; infer_instance

/-- `c_j`, the `j`-th (0-indexed) non-excluded column. -/
def col (j : ℕ) : ℕ := ((List.range (2 * j + 3)).filter (fun c => ¬ Excluded c)).getD j 0

/-- A127054 as a table. -/
def T : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, k => ∑ j ∈ Finset.range (k + 1), T n (col j)

/-- A396981 as a table. -/
def B : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 0
  | n + 1, k + 1 =>
    let s := (Nat.sqrt (8 * (k + 1)) + 1) / 2
    B (n + 1) (k + 1 - s) + (n + 1 + s - 1) * B n (k + 1)
termination_by n k => (n, k)
decreasing_by
  · apply Prod.Lex.right
    have : 1 ≤ (Nat.sqrt (8 * (k + 1)) + 1) / 2 := by
      have h : 2 ≤ Nat.sqrt (8 * (k + 1)) := Nat.le_sqrt.mpr (by omega)
      omega
    omega
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self n)

theorem main : ∀ n k : ℕ, 1 ≤ n → T n k = T (n - 1) k + B n k := by
  sorry

end OMA.S_oeis_a127054
