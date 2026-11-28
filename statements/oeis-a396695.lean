import Mathlib

/-!
# A396695: Decimal expansion of the spectral radius of the matrix L[pi, pj] = 1/lcm(pi, pj), indexed over all primes pi, pj.

Source: https://oeis.org/A396695 (OEIS Foundation, CC BY-SA 4.0).
Credit: @Solfanbtc

The entry: L is the infinite real symmetric matrix indexed by primes with L[p,q] = 1/lcm(p,q); it
is compact and positive definite on l^2, λ_inf = 0.674036... is its spectral radius, and the
finite truncations L_n (first n primes) satisfy ρ(L_n) → λ_inf monotonically from below.

Conjecture (OEIS, numerical evidence): λ_max(W_N')/N → λ_inf, where W_N'[i,j] =
floor(N/lcm(p_i,p_j)) for primes p_i, p_j ≤ N.

Formalization notes.
* p_i is the i-th prime, `Nat.nth Nat.Prime i` (i ≥ 0, p_0 = 2); the primes ≤ N are p_i for
  i < π(N).
* Both matrices are real symmetric, so their largest eigenvalue is the supremum of the Rayleigh
  quotient x^T M x over unit vectors x. (W_N' has nonnegative entries, so this is also its
  spectral radius.) λ_max(W_N') is defined this way.
* λ_inf, the spectral radius of the compact positive operator L, equals the supremum of the
  Rayleigh quotient of L over finitely supported unit vectors, i.e. the supremum over n of
  ρ(L_n) (the entry's monotone limit). It is defined as that supremum.
-/

namespace OMA.S_oeis_a396695

open Filter Topology

/-- The i-th prime (p_0 = 2). -/
noncomputable def p (i : ℕ) : ℕ := Nat.nth Nat.Prime i

/-- Largest eigenvalue of the symmetric n × n matrix M, as the supremum of the Rayleigh
quotient over unit vectors. -/
noncomputable def lamMax (n : ℕ) (M : ℕ → ℕ → ℝ) : ℝ :=
  sSup {r | ∃ x : Fin n → ℝ, ∑ i : Fin n, x i ^ 2 = 1 ∧
    r = ∑ i : Fin n, ∑ j : Fin n, M i.val j.val * x i * x j}

/-- λ_inf: the spectral radius of L[p_i, p_j] = 1/lcm(p_i, p_j). -/
noncomputable def lamInf : ℝ :=
  ⨆ n : ℕ, lamMax n fun i j => 1 / (Nat.lcm (p i) (p j) : ℝ)

/-- λ_max(W_N'), W_N'[i,j] = ⌊N / lcm(p_i, p_j)⌋ over the primes ≤ N. -/
noncomputable def lamW (N : ℕ) : ℝ :=
  lamMax (Nat.primeCounting N) fun i j => ((N / Nat.lcm (p i) (p j) : ℕ) : ℝ)

theorem main : Tendsto (fun N : ℕ => lamW N / N) atTop (𝓝 lamInf) := by
  sorry

end OMA.S_oeis_a396695
