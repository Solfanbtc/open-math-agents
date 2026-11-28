import Mathlib

/-!
# A141779: Numbers k such that A120292(k) is composite.

Source: https://oeis.org/A141779
Credit: @Solfanbtc

A120292(n) is the absolute value of the numerator of the determinant of the `n × n` matrix with
`M[i, i] = prime(i)/(1 + prime(i))` and `M[i, j] = 1` for `i ≠ j`. Equivalently, the absolute
numerator of `(1 - Σ_{k ≤ n} (prime(k) + 1)) / Π_{k ≤ n} (prime(k) + 1)`, as in the Mathematica
program. A141779 lists the `k` with `A120292(k)` composite: 58, 282, 367, ...; e.g.
`A120292(58) = 3599 = 59·61`.

Conjecture (A. Adamchuk, OEIS %C, also in A120292): all composite terms of A120292 are semiprime.
Stated as: for every `n ≥ 1`, if `A120292(n) > 1` is not prime then it has exactly two prime factors
counted with multiplicity. In Lean, `prime(i) = Nat.nth Nat.Prime i` for `i : Fin n` (0-indexed).
-/

namespace OMA.S_oeis_a141779

/-- The matrix of A120292. -/
noncomputable def M (n : ℕ) : Matrix (Fin n) (Fin n) ℚ := fun i j =>
  if i = j then (Nat.nth Nat.Prime i : ℚ) / (1 + Nat.nth Nat.Prime i) else 1

/-- A120292(n). -/
noncomputable def A120292 (n : ℕ) : ℕ := (M n).det.num.natAbs

theorem main : ∀ n : ℕ, 1 ≤ n → 1 < A120292 n → ¬ (A120292 n).Prime →
    (A120292 n).primeFactorsList.length = 2 := by
  sorry

end OMA.S_oeis_a141779
