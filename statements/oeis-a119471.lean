import Mathlib

/-!
# A119471: G.f. A(x) equals the limit of the composition of functions Fn(x) = (x + x^n) starting with F1(x) = x and repeating F{n+1}(x) = Fn(x) + Fn(x)^(n+1).

Source: https://oeis.org/A119471
Credit: @Solfanbtc

`F_1 = x` and `F_{k+1} = F_k + F_k^(k+1)` (i.e. `(x + x^(k+1)) ∘ F_k`). Since
`F_{k+1} - F_k = F_k^(k+1)` has no term below `x^(k+1)`, the coefficient of `x^n` in `F_k` is the
same for all `k ≥ n`; this is `a(n)`, and `A(x) = ∑ a(n) x^n = x + x^2 + x^3 + 4x^4 + 8x^5 + ...`
(the entry's PARI program computes `a(n)` from `F_n`; python3 reproduces the 32 listed terms).

Conjecture (P. D. Hanna, in the entry): the radius of convergence `r` of `A` satisfies `A(r) = 1`,
where `r = 0.3104429499 8756901289 ...` (equivalently, iterating `y ↦ y + y^n`, `n = 2, 3, ...`
from `y = r` gives `y → 1`). The coefficients are nonnegative, so the radius of convergence is
`r = sup {x ≥ 0 : ∑ a(n) x^n converges}`, and `A(r) = 1` means that the series converges at
`r` with sum 1. `main` states this together with the first ten digits of `r` given in the entry.
(python3, 60-digit arithmetic: from `y = 0.3104429499875690128954107166454712860635`, 4000
steps of the iteration give `y ≈ 0.99648`, still increasing slowly; from `y = 0.31044295` it
blows up.)
-/

namespace OMA.S_oeis_a119471

open PowerSeries

/-- `F k` for `k ≥ 1` (`F 0 = F 1 = X`). -/
noncomputable def F : ℕ → PowerSeries ℤ
  | 0 => X
  | 1 => X
  | k + 2 => F (k + 1) + F (k + 1) ^ (k + 2)

/-- A119471(n), with `a 0 = 0`. -/
noncomputable def a (n : ℕ) : ℤ := coeff n (F n)

/-- The radius of convergence of `∑ a(n) x^n` (nonnegative coefficients). -/
noncomputable def r : ℝ := sSup {x : ℝ | 0 ≤ x ∧ Summable fun n : ℕ => (a n : ℝ) * x ^ n}

/-- Hanna's conjecture: `A(r) = 1` at the radius of convergence `r = 0.3104429499...`. -/
theorem main : (0.3104429499 : ℝ) ≤ r ∧ r < 0.3104429500 ∧
    HasSum (fun n : ℕ => (a n : ℝ) * r ^ n) 1 := by
  sorry

end OMA.S_oeis_a119471
