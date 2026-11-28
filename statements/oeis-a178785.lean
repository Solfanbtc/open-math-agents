import Mathlib

/-!
# A178785: a(n) is the smallest n-perfect number of the form 2^(n+1)*L, where L is an odd number with exponents <= n in its prime power facto

Source: https://oeis.org/A178785
Credit: @Solfanbtc

`k`-divisors (V. Shevelev). For `k ≥ 1`, every positive integer `m` factors uniquely as
`∏ q^(m_q)` over the basis `Q^(k) = {p^((k+1)^j) : p prime, j ≥ 0}` with exponents
`m_q ∈ {0, ..., k}`: if `p^e ∥ m`, the exponents at `p, p^(k+1), p^((k+1)^2), ...` are the base-`(k+1)`
digits of `e`. A number `d` is a `k`-divisor of `m` if all its exponents in this basis are at most
those of `m`, i.e. for every prime `p` each base-`(k+1)` digit of `v_p(d)` is at most the
corresponding digit of `v_p(m)`. `m` is `k`-perfect if it equals the sum of its proper positive
`k`-divisors. A178785(n) is the smallest `n`-perfect number of the form `2^(n+1) L` with `L` odd and
all exponents of `L` at most `n` (0 if none): 60, 6552, 222768, 288288, 87360, ...
(Python3: with this definition each listed term `a(1), ..., a(5)` is `n`-perfect of that form.)

Conjecture (V. Shevelev, OEIS A178785): `a(11) = 0`, i.e. there is no 11-perfect number of the form
`2^12 L` with `L` odd and all exponents of `L` at most 11.
-/

namespace OMA.S_oeis_a178785

/-- The `i`-th base-`(k+1)` digit of `e`. -/
def digit (k e i : ℕ) : ℕ := e / (k + 1) ^ i % (k + 1)

/-- `d` is a `k`-divisor of `m`. -/
def IsKDivisor (k d m : ℕ) : Prop :=
  0 < d ∧ d ∣ m ∧ ∀ p i : ℕ, digit k (d.factorization p) i ≤ digit k (m.factorization p) i

open scoped Classical in
/-- `m` is `k`-perfect: it equals the sum of its proper `k`-divisors. -/
def IsKPerfect (k m : ℕ) : Prop :=
  0 < m ∧ ∑ d ∈ (m.properDivisors).filter (fun d => IsKDivisor k d m), d = m

/-- Shevelev's conjecture: `A178785(11) = 0`. -/
theorem main : ¬ ∃ L : ℕ, Odd L ∧ (∀ p : ℕ, L.factorization p ≤ 11) ∧ IsKPerfect 11 (2 ^ 12 * L) := by
  sorry

end OMA.S_oeis_a178785
