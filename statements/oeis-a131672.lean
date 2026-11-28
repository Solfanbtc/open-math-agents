import Mathlib

/-!
# A131672: a(n) is the smallest k >= 1 such that the expansion of the inverse of the k-th cyclotomic polynomial has n or -n as a coefficient, or -1 if no such k exists.

Source: https://oeis.org/A131672
Credit: @Solfanbtc

`Φ_k` is the `k`-th cyclotomic polynomial. Its constant term is `±1`, so `1/Φ_k(x)` is a power
series with integer coefficients. It is the unique `G ∈ ℤ⟦X⟧` with `Φ_k G = 1`.

Conjectures (Jianing Song, May 26 2021, entry comment):
1. `a(n) > 0` exists for all `n`: for every `n ≥ 1` there is a `k ≥ 1` such that `n` or `-n`
   is a coefficient of the expansion of `1/Φ_k(x)`.
2. For every `k > 2` there is a positive integer `m` such that the set of coefficients of the
   expansion of `1/Φ_k(x)` is exactly `{-m, -(m-1), ..., m-1, m}`.
(For `k = 1, 2` the coefficient sets are `{-1}` and `{-1, 1}`, hence `k > 2`.) Both are
stated. A python check (`1/Φ_k = -Ψ_k (1 + x^k + x^(2k) + ...)` with `Ψ_k = (x^k - 1)/Φ_k`)
confirms Conjecture 2 for all `3 ≤ k ≤ 1200`, and the first occurrences of coefficient size 2
and 3 at `k = 561` and `k = 1155`, matching `a(2)`, `a(3)`.
-/

namespace OMA.S_oeis_a131672

open PowerSeries

/-- Song's Conjectures 1 and 2 on the coefficients of inverse cyclotomic series. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ ∃ G : ℤ⟦X⟧,
      (Polynomial.cyclotomic k ℤ : ℤ⟦X⟧) * G = 1 ∧
        ∃ i : ℕ, coeff i G = n ∨ coeff i G = -(n : ℤ)) ∧
    (∀ k : ℕ, 2 < k → ∀ G : ℤ⟦X⟧, (Polynomial.cyclotomic k ℤ : ℤ⟦X⟧) * G = 1 →
      ∃ m : ℤ, 1 ≤ m ∧ Set.range (fun i => coeff i G) = Set.Icc (-m) m) := by
  sorry

end OMA.S_oeis_a131672
