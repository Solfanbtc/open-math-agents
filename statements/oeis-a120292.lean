import Mathlib

/-!
# A120292: Absolute value of numerator of determinant of n X n matrix with elements M[i,j] = prime(i)/(1+prime(i)) if i=j and 1 otherwise.

Source: https://oeis.org/A120292
Credit: @Solfanbtc

`M_n` is the `n × n` rational matrix with diagonal entries `p_i / (1 + p_i)` (`p_i` the `i`-th
prime, `Nat.nth Nat.Prime` on `Fin n`) and all other entries `1`; `a(n)` (`n ≥ 1`) is the absolute
value of the numerator of `det M_n` in lowest terms. (The entry's second program gives
`det M_n = (1 - Σ_k (p_k + 1)) / Π_k (p_k + 1)`.) Checked with python: this reproduces every term
of %S, %T, %U; the composite terms for `n < 1300` are `3599 = 59·61` (`n = 58`), `118477`,
`210589`, …, `3230069` (`n = 1299`), all semiprimes (A141781).

Conjecture (Alexander Adamchuk, in the entry): all composite terms are semiprime, i.e. whenever
`a(n) > 1` is not prime, it has exactly two prime factors counted with multiplicity.
-/

namespace OMA.S_oeis_a120292

/-- The matrix `M_n`. -/
noncomputable def M (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j =>
    if i = j then (Nat.nth Nat.Prime i : ℚ) / (1 + Nat.nth Nat.Prime i) else 1

/-- `a(n) = |numerator(det M_n)|`. -/
noncomputable def a (n : ℕ) : ℕ := (M n).det.num.natAbs

/-- Every composite term of A120292 is a semiprime. -/
theorem main : ∀ n : ℕ, 1 ≤ n → 1 < a n → ¬ (a n).Prime →
    (a n).primeFactorsList.length = 2 := by
  sorry

end OMA.S_oeis_a120292
