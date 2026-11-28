import Mathlib

/-!
# A096597: Triangle read by rows: T[n,m] = number of plane partitions of n whose 3-dimensional Ferrers plot just fits inside an m X m X m box

Source: https://oeis.org/A096597
Credit: @Solfanbtc

`T(n, m)` (`1 ≤ m ≤ n`) is the number of plane partitions of `n` with
`max(largest part, number of rows, number of columns) = m`.

Conjecture (OEIS %C): the last `floor(n/2)` terms of each row, read backwards, are
`3 · A091360`, where A091360 is the partial sums of A000219 (plane partitions): for every `n ≥ 1`
and `0 ≤ k < floor(n/2)`, `T(n, n - k) = 3 · Σ_{j=0}^{k} A000219(j)`. E.g. row 8 is
`0, 1, 42, 60, 33, 15, 6, 3`, and read backwards its first four terms are
`3, 6, 15, 33 = 3·(1, 2, 5, 11)`. In row 9 the fifth term, 69, is not `3·24`, so the range is
sharp. Checked against the data for `n ≤ 12`.

Encoding: a plane partition of `n` is an array of nonnegative integers, weakly decreasing
along rows and columns, with sum `n`. Every such array is supported on `[0,n) × [0,n)` with
entries `≤ n`, so plane partitions of `n` are encoded exactly as antitone arrays
`Fin n → Fin n → Fin (n+1)` with sum `n`. For `n = 0` there is one, the empty partition. The
number of rows (columns) is the number of nonzero entries in the first column (row), and the
largest part is the corner entry. Evaluated in Lean (computable copies of these
definitions): `numPP 0..3 = 1, 1, 3, 6` and rows `T(2, ·) = 0, 3`, `T(3, ·) = 0, 3, 3`.
-/

namespace OMA.S_oeis_a096597

/-- Plane partitions of `n`, as antitone `n × n` arrays with sum `n`. -/
def IsPP (n : ℕ) (f : Fin n → Fin n → Fin (n + 1)) : Prop :=
  (∀ i i' j, i ≤ i' → f i' j ≤ f i j) ∧ (∀ i j j', j ≤ j' → f i j' ≤ f i j) ∧
    ∑ i, ∑ j, ((f i j : ℕ)) = n

/-- `max(largest part, number of rows, number of columns)` of a plane partition of `n ≥ 1`. -/
def boxSize {n : ℕ} (hn : 0 < n) (f : Fin n → Fin n → Fin (n + 1)) : ℕ :=
  max (f ⟨0, hn⟩ ⟨0, hn⟩ : ℕ)
    (max (Finset.univ.filter (fun i => 0 < (f i ⟨0, hn⟩ : ℕ))).card
      (Finset.univ.filter (fun j => 0 < (f ⟨0, hn⟩ j : ℕ))).card)

/-- A000219(n): the number of plane partitions of `n`. -/
noncomputable def numPP (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun f : Fin n → Fin n → Fin (n + 1) => IsPP n f)).card

/-- `T(n, m)` for `n ≥ 1`. -/
noncomputable def T {n : ℕ} (hn : 0 < n) (m : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter
    (fun f : Fin n → Fin n → Fin (n + 1) => IsPP n f ∧ boxSize hn f = m)).card

theorem main : ∀ (n : ℕ) (hn : 0 < n), ∀ k < n / 2,
    T hn (n - k) = 3 * ∑ j ∈ Finset.range (k + 1), numPP j := by
  sorry

end OMA.S_oeis_a096597
