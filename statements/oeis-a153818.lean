import Mathlib

/-!
# A153818: a(n) = Sum_{k=1..n} floor(n^2/k^2).

Source: https://oeis.org/A153818
Credit: @Solfanbtc

`a(n) = Σ_{k=1}^{n} ⌊n^2/k^2⌋`. B. Cloitre (Jan 22 2013) gives the asymptotic formula
`a(n) = ζ(2) n^2 + ζ(1/2) n + O(n^(1/2))`, and conjectures the sharper error term:

Conjecture (B. Cloitre, OEIS A153818): `a(n) = ζ(2) n^2 + ζ(1/2) n + O(n^0.5 / log n)`.

`ζ(2) = π^2/6`; `ζ(1/2) = -1.4603545...` is the value of Mathlib's `riemannZeta` at `1/2` (a real
number; we take the real part of the complex value). Python3: the error divided by `√n / log n` is
about 4.4, 1.6, 0.56, 0.58 at `n = 10^3, 10^4, 3·10^4, 10^5`.
-/

namespace OMA.S_oeis_a153818

open Asymptotics Filter

/-- A153818(n). -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, n ^ 2 / k ^ 2

/-- Cloitre's conjectured error term. -/
theorem main :
    (fun n : ℕ => (a n : ℝ) - Real.pi ^ 2 / 6 * (n : ℝ) ^ 2 - (riemannZeta (1 / 2)).re * n) =O[atTop]
      (fun n : ℕ => Real.sqrt n / Real.log n) := by
  sorry

end OMA.S_oeis_a153818
