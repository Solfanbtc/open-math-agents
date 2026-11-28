import Mathlib

/-!
# A144264: Numbers k such that A014085(k) = A014085(k+1).

Source: https://oeis.org/A144264
Credit: @Solfanbtc

A014085(n) is the number of primes between `n^2` and `(n+1)^2`, i.e. `π((n+1)^2) - π(n^2)`
(squares are not prime, so the endpoint convention is irrelevant). A144264 (offset 1) lists the
numbers `k ≥ 1` with A014085(k) = A014085(k+1): 1, 2, 12, 18, 20, 21, 29, 36, 59, ...

Conjecture (OEIS A144264): the sequence is infinite.
Checked by `#eval`: the definitions give the listed terms of A014085 and all 21 listed terms.
-/

namespace OMA.S_oeis_a144264

/-- A014085(n): the number of primes between `n^2` and `(n+1)^2`. -/
def A014085 (n : ℕ) : ℕ := Nat.primeCounting ((n + 1) ^ 2) - Nat.primeCounting (n ^ 2)

/-- Conjecture: infinitely many `k ≥ 1` have A014085(k) = A014085(k+1). -/
theorem main : {k : ℕ | 1 ≤ k ∧ A014085 k = A014085 (k + 1)}.Infinite := by
  sorry

end OMA.S_oeis_a144264
