import Mathlib

/-!
# A177960: Numbers of the form A001317(t), excluding those at places of the form t=m*(2^k-1), m>=0, k>=2.

Source: https://oeis.org/A177960
Credit: @Solfanbtc

For `m ≥ 2`, the `m`-nomial coefficients are the coefficients of `(1 + x + ... + x^(m-1))^n`;
reducing row `n` mod 2 and reading the bits as a binary number gives `R_m(n) = Σ_j [c_j odd] 2^j`
(the rows are palindromic, so the bit order does not matter). `R_2` is A001317 (Sierpinski's
triangle rows), `R_3` is A038184, `R_4` is A177882, ...
A177960 lists the values `A001317(t)` with `t` not of the form `m (2^k - 1)`, `m ≥ 0`, `k ≥ 2`
(so `t = 0` is excluded): 3, 5, 17, 51, 257, 1285, ...

Conjecture (OEIS A177960): considering the `m`-nomial triangles mod 2 for every `m ≥ 2`, the
sequence lists exactly the terms of A001317 that lie in none of the sequences `R_m`, `m ≥ 3`
(A038184, A177882, ...). We state it as an equality of sets of values. Python3 confirms it for the
values `A001317(t)`, `t ≤ 60`.
-/

namespace OMA.S_oeis_a177960

open Polynomial

/-- `R_m(n)`: row `n` of the `m`-nomial triangle mod 2, read in binary. -/
noncomputable def R (m n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range ((m - 1) * n + 1),
    if Odd (((∑ i ∈ Finset.range m, (X : ℕ[X]) ^ i) ^ n).coeff j) then 2 ^ j else 0

/-- `t` has the form `m (2^k - 1)` with `m ≥ 0` and `k ≥ 2`. -/
def Excluded (t : ℕ) : Prop := ∃ m k : ℕ, 2 ≤ k ∧ t = m * (2 ^ k - 1)

/-- The conjectured characterization of A177960. -/
theorem main :
    {v : ℕ | ∃ t, ¬ Excluded t ∧ v = R 2 t} =
      {v : ℕ | (∃ t, v = R 2 t) ∧ ∀ m : ℕ, 3 ≤ m → ∀ n : ℕ, v ≠ R m n} := by
  sorry

end OMA.S_oeis_a177960
