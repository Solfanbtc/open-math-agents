import Mathlib

/-!
# A126892: a(n) = row of Wythoff's array T(n,j) containing the sequence of values T(n,j-1) + T(n,j+1).

Source: https://oeis.org/A126892
Credit: @Solfanbtc

Wythoff's array (A035513), rows and columns from 0, as in the entry's Mathematica program:
`T(i, j) = i F(j+1) + F(j+2) ⌊(i+1) φ⌋`. With `U(i, j) = T(i, j-1) + T(i, j+1)`, the entry's
program takes `a(n)` as the least `v` such that `(U(n,1), U(n,2))` or `(U(n,3), U(n,4))` equals
`(T(v,0), T(v,1))` (the two offsets described in the first comment): 1, 15, 8, 12, 44, ...
(python3 reproduces the 56 listed terms).

`Z(n)` is the Zeckendorf representation, the set of indices `i ≥ 2` with `n = ∑_{i ∈ Z(n)} F(i)`
(Mathlib's `Nat.zeckendorf`, same Fibonacci indexing as the entry). `n` "ends in 1" iff
`2 ∈ Z(n)`. The 0-endings of the first comment are 10100, 101000100, 1010001000100, ...; the
`k`-th one (`k ≥ 0`) has `4k + 5` digits, for the positions `2, ..., 4k + 6`, with 1's exactly at
`4, 8, ..., 4(k+1)` and `4(k+1) + 2` (values 11, 79, 545, ... as in the entry). `H` is
Hofstadter's G sequence A005206: `H(0) = 0`, `H(n) = n - H(H(n-1))`.

Conjecture (K. J. Ramsey, in the entry): if `n` ends in 1, then
`a(n) = 15 + 29 H(n - H(n)) + 18 (n - H(n) - H(n - H(n)))`; otherwise, if `n` has one of the
0-endings, `a(n) = a(n+1) - 11`; otherwise `a(n) = 1 + 7 H(H(n)) + 4 (H(n) - H(H(n)))`.
python3: true for `0 ≤ n < 2999`.
-/

namespace OMA.S_oeis_a126892

/-- Wythoff's array. -/
noncomputable def T (i j : ℕ) : ℕ :=
  i * Nat.fib (j + 1) + Nat.fib (j + 2) * ⌊((i : ℝ) + 1) * Real.goldenRatio⌋₊

/-- `U(i, j) = T(i, j-1) + T(i, j+1)`. -/
noncomputable def U (i j : ℕ) : ℕ := T i (j - 1) + T i (j + 1)

/-- A126892(n). -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {v | (U n 1 = T v 0 ∧ U n 2 = T v 1) ∨ (U n 3 = T v 0 ∧ U n 4 = T v 1)}

/-- Values of Hofstadter's G sequence `H(0), ..., H(n)`. -/
def Hlist : ℕ → List ℕ
  | 0 => [0]
  | n + 1 => let l := Hlist n; l ++ [n + 1 - l.getD (l.getD n 0) 0]

/-- Hofstadter's G sequence A005206. -/
def H (n : ℕ) : ℕ := (Hlist n).getD n 0

/-- The Zeckendorf representation of `n` has the `k`-th 0-ending. -/
def HasZeroEnding (n : ℕ) (k : ℕ) : Prop :=
  ∀ p, 2 ≤ p → p ≤ 4 * k + 6 →
    (p ∈ Nat.zeckendorf n ↔ ((4 ∣ p ∧ p ≤ 4 * (k + 1)) ∨ p = 4 * (k + 1) + 2))

/-- Ramsey's conjectured formula for A126892. -/
theorem main : ∀ n : ℕ,
    (2 ∈ Nat.zeckendorf n →
      (a n : ℤ) = 15 + 29 * H (n - H n) + 18 * ((n : ℤ) - H n - H (n - H n))) ∧
    (2 ∉ Nat.zeckendorf n → (∃ k, HasZeroEnding n k) → (a n : ℤ) = a (n + 1) - 11) ∧
    (2 ∉ Nat.zeckendorf n → (¬ ∃ k, HasZeroEnding n k) →
      (a n : ℤ) = 1 + 7 * H (H n) + 4 * ((H n : ℤ) - H (H n))) := by
  sorry

end OMA.S_oeis_a126892
