import Mathlib

/-!
# A181547: a(n) = Sum_{k=0..floor(n/2)} C(n-k,k)^5.

Source: https://oeis.org/A181547
Credit: @Solfanbtc

Claim (entry comment, Paul D. Hanna): given F(n, L) = Σ_{k=0..⌊n/2⌋} C(n-k, k)^L,
lim_{n→∞} F(n+1, L)/F(n, L) = (Fibonacci(L)·√5 + Lucas(L))/2 for every L ≥ 0.
(The right side equals φ^L, φ the golden ratio; A181547 is the case L = 5.)

Conventions: Fibonacci(L) = `Nat.fib L` (A000045) and Lucas(L) = A000032(L) = 2·F(L+1) - F(L)
(so Lucas(0) = 2, Lucas(1) = 1, Lucas(2) = 3). The ratio is taken in ℝ; F(n, L) ≥ 1 for all n.
A python check gives F(401, L)/F(400, L) = 1.0025, 1.6180, 2.6156, 11.06 for L = 0, 1, 2, 5,
against φ^L = 1, 1.618, 2.618, 11.09 (slow convergence for larger L).
-/

namespace OMA.S_oeis_a181547

/-- F(n, L) = Σ_{k=0..⌊n/2⌋} C(n-k, k)^L. -/
def F (n L : ℕ) : ℕ := ∑ k ∈ Finset.range (n / 2 + 1), ((n - k).choose k) ^ L

/-- Lucas numbers A000032: L(m) = 2·F(m+1) - F(m). -/
def lucas (m : ℕ) : ℤ := 2 * (Nat.fib (m + 1) : ℤ) - Nat.fib m

theorem main : ∀ L : ℕ,
    Filter.Tendsto (fun n : ℕ => (F (n + 1) L : ℝ) / F n L) Filter.atTop
      (nhds (((Nat.fib L : ℝ) * Real.sqrt 5 + (lucas L : ℝ)) / 2)) := by
  sorry

end OMA.S_oeis_a181547
