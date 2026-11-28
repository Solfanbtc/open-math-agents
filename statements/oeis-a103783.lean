import Mathlib

/-!
# A103783: Primes of the form primorial P(k)*n-1 with minimal n, n>0, k>=2.

Source: https://oeis.org/A103783
Credit: @Solfanbtc

`P(k)` is the `k`-th primorial, the product of the first `k` primes; with `p_k` the `k`-th prime
(`Nat.nth Nat.Prime (k - 1)`), `P(k) = primorial p_k` (Mathlib's `primorial m` is the product of
the primes `≤ m`). `a(k)` is the prime `P(k) · n - 1` with the least `n > 0` (`k ≥ 2`).
Checked with python (Miller–Rabin): the least such `n` reproduces every term of %S, %T, %U
(`k = 2..17`), and `n < p_k²` for every `2 ≤ k < 120`.

Conjectures (Lei Zhou, in the entry): weak — the sequence is defined for all `k ≥ 2` (some
`P(k) · n - 1` with `n > 0` is prime); strong — the least such `n` satisfies `n < p_k²`.
The strong conjecture, stated in `main`, implies the weak one (and the weak one alone follows
from Dirichlet's theorem).
-/

namespace OMA.S_oeis_a103783

/-- For every `k ≥ 2`, `P(k) · n - 1` is prime for some `0 < n < p_k²`. -/
theorem main : ∀ k : ℕ, 2 ≤ k → ∃ n : ℕ, 0 < n ∧ n < (Nat.nth Nat.Prime (k - 1)) ^ 2 ∧
    (primorial (Nat.nth Nat.Prime (k - 1)) * n - 1).Prime := by
  sorry

end OMA.S_oeis_a103783
