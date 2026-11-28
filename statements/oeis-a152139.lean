import Mathlib

/-!
# A152139: Correlation classes of pairs of different words.

Source: https://oeis.org/A152139
Credit: @Solfanbtc

For words `X, Y` of length `m` over an alphabet of size `q`, the correlation `XY` (Guibas–Odlyzko)
is the binary word of length `m` whose `i`-th letter (`0 ≤ i < m`) is 1 iff the suffix of `X`
starting at position `i` equals the prefix of `Y` of length `m - i`. The correlation matrix of a
pair is `M = [XX XY; YX YY]`; two matrices are equivalent if they differ by transposition (swap
`XY` and `YX`) and/or exchange of `X` and `Y` (giving `[YY YX; XY XX]`). `b(m, q)` is the number of
equivalence classes of correlation matrices of pairs of *different* `q`-ary words of length `m`;
A152139 lists `b(m, q)` for `1 ≤ q ≤ 2m` as `a(m(m-1) + q)`: 0, 1; 0, 3, 6, 6; 0, 11, 20, 20, 20, 20;
... (python3 with this definition reproduces the data for `m ≤ 5`).

Conjecture (P. Leopardi, OEIS A152139; verified for `m ≤ 8`): `b(m, q) = b(m, 4)` for all `q > 4`.
We state it for all `m ≥ 1` and `q > 4`.
-/

namespace OMA.S_oeis_a152139

/-- The correlation of `X` and `Y`. -/
def corr {m q : ℕ} (X Y : Fin m → Fin q) : Fin m → Bool :=
  fun i => decide (∀ j : Fin m, ∀ h : (i : ℕ) + j < m, X ⟨i + j, h⟩ = Y j)

/-- The four entries `(XX, XY, YX, YY)` of the correlation matrix. -/
def corrMat {m q : ℕ} (X Y : Fin m → Fin q) :
    (Fin m → Bool) × (Fin m → Bool) × (Fin m → Bool) × (Fin m → Bool) :=
  (corr X X, corr X Y, corr Y X, corr Y Y)

/-- The equivalence class of a correlation matrix under transposition and exchange of the words. -/
def cls {m : ℕ} (M : (Fin m → Bool) × (Fin m → Bool) × (Fin m → Bool) × (Fin m → Bool)) :
    Set ((Fin m → Bool) × (Fin m → Bool) × (Fin m → Bool) × (Fin m → Bool)) :=
  {(M.1, M.2.1, M.2.2.1, M.2.2.2), (M.1, M.2.2.1, M.2.1, M.2.2.2),
    (M.2.2.2, M.2.2.1, M.2.1, M.1), (M.2.2.2, M.2.1, M.2.2.1, M.1)}

/-- `b(m, q)`: the number of correlation classes of pairs of different `q`-ary words of length `m`. -/
noncomputable def b (m q : ℕ) : ℕ :=
  {S | ∃ X Y : Fin m → Fin q, X ≠ Y ∧ S = cls (corrMat X Y)}.ncard

/-- Leopardi's conjecture: `b(m, q) = b(m, 4)` for all `q > 4`. -/
theorem main : ∀ m q : ℕ, 1 ≤ m → 4 < q → b m q = b m 4 := by
  sorry

end OMA.S_oeis_a152139
