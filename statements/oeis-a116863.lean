import Mathlib

/-!
# A116863: Array used to find the eigenvalues of the quadratic Casimir operator for the Lie algebras A_n = su(n+1), n>=1.

Source: https://oeis.org/A116863
Credit: @Solfanbtc

For `n ≥ 1` let `C(n)` be the `n × n` Cartan matrix of `A_n` (Mathlib's `CartanMatrix.A n`:
2 on the diagonal, -1 next to it) and `Q = (n+1) C(n)⁻¹`. The polynomial of the entry is
`C2_n(a) = (2 + a)ᵀ Q a = ∑_{i,j} (2 + a_i) Q_{ij} a_j`. Row `n` of the array lists its
coefficients: first the quadratic ones, for `a_i a_j` with `i ≤ j` (`Q_{ii}` if `i = j`,
`Q_{ij} + Q_{ji}` if `i < j`), in the order 11, 12, ..., 1n, 22, ..., nn; then the linear ones,
for `a_j`, `2 ∑_i Q_{ij}`. E.g. row 3: 3, 4, 2, 4, 4, 3, 12, 16, 12. python3 (exact inverse)
reproduces the 70 listed terms.

Conjecture (W. Lang, in the entry): the row sums are `3 A002415(n+1)`, where
`A002415(m) = m^2 (m^2 - 1)/12`: 3, 18, 60, 150, 315, ... (python3: true for `n ≤ 11`).
-/

namespace OMA.S_oeis_a116863

open Matrix

/-- `Q = (n+1) C(n)⁻¹` for the Cartan matrix `C(n)` of `A_n`. -/
noncomputable def Q (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  ((n : ℚ) + 1) • ((CartanMatrix.A n).map (Int.cast : ℤ → ℚ))⁻¹

/-- The sum of row `n`: all quadratic coefficients (`i ≤ j`) plus all linear coefficients. -/
noncomputable def rowSum (n : ℕ) : ℚ :=
  (∑ i : Fin n, ∑ j : Fin n, if i = j then Q n i i else if i < j then Q n i j + Q n j i else 0) +
    ∑ j : Fin n, 2 * ∑ i : Fin n, Q n i j

/-- A002415(m) = m^2 (m^2 - 1) / 12. -/
def A002415 (m : ℕ) : ℕ := m ^ 2 * (m ^ 2 - 1) / 12

/-- Conjecture: the row sums are `3 A002415(n+1)`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → rowSum n = 3 * (A002415 (n + 1) : ℚ) := by
  sorry

end OMA.S_oeis_a116863
