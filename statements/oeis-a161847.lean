import Mathlib

/-!
# A161847: Denominator of the ratio (prime((n+1)^2) - prime(n^2))/prime(n).

Source: https://oeis.org/A161847
Credit: @Solfanbtc

Claim (entry comment): the sequence (prime((n+1)²) - prime(n²)) / prime(n) converges to 4.

Conventions: prime(k) is the k-th prime with prime(1) = 2, i.e. `Nat.nth Nat.Prime (k - 1)`; the
ratio is taken in ℝ. Heuristically prime(n²) ≈ 2n² log n, so the numerator is ≈ 4n log n and
prime(n) ≈ n log n. A proof would need prime counts in intervals of length about √x·√(log x),
beyond current short-interval results. Numerically (python, primes below 10^7) the ratio is 4.14,
4.30, 4.11, 4.25, 4.19 at n = 10, 100, 300, 600, 800.
-/

namespace OMA.S_oeis_a161847

/-- prime(k), the k-th prime (prime(1) = 2). -/
noncomputable def prime (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

theorem main :
    Filter.Tendsto
      (fun n : ℕ => ((prime ((n + 1) ^ 2) : ℝ) - prime (n ^ 2)) / prime n)
      Filter.atTop (nhds 4) := by
  sorry

end OMA.S_oeis_a161847
