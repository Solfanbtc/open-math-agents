import Mathlib

/-!
# A342877: a(n) = 1 if the average distance between consecutive first n primes is greater than that of the first n-1 primes, otherwise a(n) = 0, for n > 2.

Source: https://oeis.org/A342877
Credit: @Solfanbtc

Claim (entry comment): lim_{n→∞} (1/n)·Σ_{i=1..n} a(i) < 1/2. Read as stated: the limit exists
and is less than 1/2. (The entry's heuristic, gaps of a Poisson process, suggests a limit near
e^(-1) ≈ 0.3679.)

Definition. With p_1 = 2, p_2 = 3, ..., the average distance between consecutive primes among the
first n primes is (p_n - 2)/(n - 1); for n ≥ 3, a(n) = 1 if (p_n - 2)/(n - 1) > (p_(n-1) - 2)/(n - 2),
otherwise 0. The offset is 3, so the sum starts at i = 3 (a(1), a(2) are undefined; two terms do
not affect the limit). In Lean p_i = `Nat.nth Nat.Prime (i - 1)`, and the comparison is
cross-multiplied in ℕ. A python check reproduces the 34 listed terms; the running mean is 0.474,
0.446, 0.413, 0.403 at n = 10^3, 10^4, 10^5 and 664579 (primes below 10^7).
-/

namespace OMA.S_oeis_a342877

/-- p_i, the i-th prime (p_1 = 2). -/
noncomputable def p (i : ℕ) : ℕ := Nat.nth Nat.Prime (i - 1)

/-- A342877(n) for n ≥ 3. -/
noncomputable def a (n : ℕ) : ℕ := if (p (n - 1) - 2) * (n - 1) < (p n - 2) * (n - 2) then 1 else 0

theorem main :
    ∃ L : ℝ, L < 1 / 2 ∧
      Filter.Tendsto (fun n : ℕ => (∑ i ∈ Finset.Icc 3 n, (a i : ℝ)) / n) Filter.atTop (nhds L) := by
  sorry

end OMA.S_oeis_a342877
