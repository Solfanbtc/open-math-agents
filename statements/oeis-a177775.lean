import Mathlib

/-!
# A177775: G.f. A(x) satisfies: [x^n] A^{n}(x) = [x^n] A^{n-1}(x) for n > 2 where A^{n+1}(x) = A^{n}(A(x)) denotes iteration with A^0(x)=x.

Source: https://oeis.org/A177775
Credit: @Solfanbtc

`A(x) = x + x^2 + Σ_{n ≥ 3} a(n) x^n` (offset 1; `a(1) = a(2) = 1`, as in the entry's PARI program)
is determined by `[x^n] A^{∘n}(x) = [x^n] A^{∘(n-1)}(x)` for `n > 2`, where `A^{∘0}(x) = x` and
`A^{∘(k+1)}(x) = A^{∘k}(A(x))`: the coefficient `a(n)` enters `[x^n] A^{∘k}` with weight `k`, so the
condition at `n` fixes `a(n)` (the solution has integer coefficients; the entry computes it so).
Data: 1, 1, -4, 39, -580, 11480, -285116, 8617217, ...

Conjecture (P. D. Hanna, May 19 2026, OEIS A177775): `a(n)` is odd iff `n` is a power of 2.
We state it for every integer power series `A` satisfying the defining conditions (there is exactly
one), for all `n ≥ 1`; composition is `PowerSeries.subst`. The 19 listed terms satisfy it (odd
exactly at `n = 1, 2, 4, 8, 16`).
-/

namespace OMA.S_oeis_a177775

open PowerSeries

/-- The `k`-th iterate `A^{∘k}` of `A`. -/
noncomputable def iter (A : ℤ⟦X⟧) : ℕ → ℤ⟦X⟧
  | 0 => X
  | k + 1 => PowerSeries.subst A (iter A k)

/-- Hanna's conjecture. -/
theorem main : ∀ A : ℤ⟦X⟧, coeff 0 A = 0 → coeff 1 A = 1 → coeff 2 A = 1 →
    (∀ n : ℕ, 3 ≤ n → coeff n (iter A n) = coeff n (iter A (n - 1))) →
    ∀ n : ℕ, 1 ≤ n → (Odd (coeff n A) ↔ ∃ e : ℕ, n = 2 ^ e) := by
  sorry

end OMA.S_oeis_a177775
