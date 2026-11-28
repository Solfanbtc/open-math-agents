import Mathlib

/-!
# A096732: a(n)=det(Mn) where Mn is the n X n matrix m(i,j)=i^j*j^i.

Source: https://oeis.org/A096732
Credit: @Solfanbtc

`a(n) = det (i^j · j^i)_{1 ≤ i, j ≤ n}` (indices shifted to `Fin n`). Checked with python
(exact determinants): this reproduces every term of %S, %T, %U (`a(1..8)`), and
`a(n)^(1/n²)/n` is `0.657, 0.552, 0.507, 0.490, 0.480` for `n = 8, 20, 40, 60, 80`, slowly
decreasing towards `2 e^(-3/2) = 0.4463…`.

Conjecture (Vaclav Kotesovec, in the entry): `lim_{n→∞} a(n)^(1/n²) / n = 2 · exp(-3/2)`.
-/

namespace OMA.S_oeis_a096732

/-- `a(n) = det (i^j · j^i)` for `1 ≤ i, j ≤ n`. -/
def a (n : ℕ) : ℤ :=
  (Matrix.of fun i j : Fin n => ((i : ℤ) + 1) ^ ((j : ℕ) + 1) * ((j : ℤ) + 1) ^ ((i : ℕ) + 1)).det

/-- `a(n)^(1/n²) / n → 2 e^(-3/2)`. -/
theorem main : Filter.Tendsto (fun n : ℕ => (a n : ℝ) ^ (1 / (n : ℝ) ^ 2) / n) Filter.atTop
    (nhds (2 * Real.exp (-3 / 2))) := by
  sorry

end OMA.S_oeis_a096732
