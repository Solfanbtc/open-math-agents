import Mathlib

/-!
# A125172: Triangle T(n,k) with partial column sums of the even-indexed Fibonacci numbers.

Source: https://oeis.org/A125172
Credit: @Solfanbtc

A125172 (rows `n ≥ 1`, `1 ≤ k ≤ n`): `T(n, 1) = F(2n)` and `T(n, k) = T(n-1, k-1) + T(n-1, k)` for
`k > 1`. Rows: `1; 3, 1; 8, 4, 1; 21, 12, 5, 1; ...` R. J. Mathar (OEIS %F) notes `T(n, k) = A125171(n, k)`,
i.e. A125172 is A125171 without its column `k = 0`. A125171 is the Riordan array
`((1-x)/(1-3x+x²), x/(1-x))`, with column 0 the odd-indexed Fibonacci numbers `F(2n+1)` and
`T(n, k) = T(n-1, k) + T(n-1, k-1)`. So we define one table `T` (A125171, rows `n ≥ 0`) whose
entries with `k ≥ 1` are A125172.

A121460(n, k) (`1 ≤ k ≤ n`) is the number of nondecreasing Dyck paths of semilength `n` with
`k` returns to the x-axis. A Dyck path is nondecreasing when the altitudes of its valleys
(a `D` step followed by a `U` step) are weakly increasing from left to right. Encoded as
`U = true`, `D = false`, on `Fin (2n) → Bool`.

Conjecture (R. J. Mathar, Sep 06 2011, OEIS %F): `T(n, k) = T(n, k-1) - A121460(n+1, k)`.
Stated for `n ≥ 1`, `1 ≤ k ≤ n`. For `k = 1` it uses `T(n, 0) = A125171(n, 0) = F(2n+1)`, per
Mathar's identification. Checked in Python by brute force for `n ≤ 8`, where the Dyck path
count also reproduces A121460's rows `1; 1, 1; 2, 2, 1; 5, 4, 3, 1; ...`. Computable copies of these Lean
definitions give rows 5 and 6 of A121460 and row 5 of A125172 as in the data.
-/

namespace OMA.S_oeis_a125172

/-- A125171 (and A125172 for `k ≥ 1`). -/
def T : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => Nat.fib (2 * n + 3)
  | n + 1, k + 1 => T n (k + 1) + T n k

/-- Height after the first `i` steps. -/
def height {m : ℕ} (p : Fin m → Bool) (i : ℕ) : ℤ :=
  ∑ j : Fin m, if (j : ℕ) < i then (if p j then 1 else -1) else 0

/-- `p` is a Dyck path of semilength `n`. -/
def IsDyck {n : ℕ} (p : Fin (2 * n) → Bool) : Prop :=
  (∀ i ≤ 2 * n, 0 ≤ height p i) ∧ height p (2 * n) = 0

/-- The number of returns to the x-axis. -/
def returns {n : ℕ} (p : Fin (2 * n) → Bool) : ℕ :=
  ((Finset.Icc 1 (2 * n)).filter (fun i => height p i = 0)).card

/-- Valleys at positions `i < i'` have nondecreasing altitudes. A valley at position `i`
(`1 ≤ i < 2n`) is step `i` (0-indexed `i-1`) down and step `i+1` (0-indexed `i`) up, at
altitude `height p i`. -/
def Nondecreasing {n : ℕ} (p : Fin (2 * n) → Bool) : Prop :=
  ∀ i i' : Fin (2 * n), 1 ≤ (i : ℕ) → (i : ℕ) < i' →
    p ⟨i - 1, by omega⟩ = false → p i = true →
    p ⟨i' - 1, by omega⟩ = false → p i' = true →
    height p i ≤ height p i'

/-- A121460(n, k). -/
noncomputable def A121460 (n k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Fin (2 * n) → Bool =>
    IsDyck p ∧ Nondecreasing p ∧ returns p = k)).card

theorem main : ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → k ≤ n →
    (T n k : ℤ) = T n (k - 1) - A121460 (n + 1) k := by
  sorry

end OMA.S_oeis_a125172
