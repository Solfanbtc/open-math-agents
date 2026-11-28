import Mathlib

/-!
# A152454: Irregular triangle in which row n lists the numbers whose proper divisors sum to n.

Source: https://oeis.org/A152454
Credit: @Solfanbtc

Row `n` (`n ≥ 2`) lists the numbers `m` whose proper divisors sum to `n`, i.e. `s(m) = σ(m) - m = n`
(A001065); every row is finite since `s(m) > √m` for composite `m`, and `s(p) = 1` for primes.

Claim (OEIS A152454): when `n > 7` is odd, the largest number in row `n` is less than
`((n-1)/2)^2` and, "if a strong form of the Goldbach conjecture is true", has the form `pq` with
primes `p < q` and `p + q = n - 1`.
We state the conditional part, reading "a strong form of the Goldbach conjecture" as: every even
integer greater than 6 is the sum of two distinct primes. Under it, for every odd `n > 7` the
greatest element of row `n` is `pq` for some primes `p < q` with `p + q = n - 1`.
Python3: the conclusion holds for all odd `9 ≤ n ≤ 399`.
-/

namespace OMA.S_oeis_a152454

/-- The sum of the proper divisors of `m`. -/
def s (m : ℕ) : ℕ := ∑ d ∈ m.properDivisors, d

/-- Strong Goldbach: every even integer greater than 6 is a sum of two distinct primes. -/
def StrongGoldbach : Prop :=
  ∀ e : ℕ, 6 < e → Even e → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = e

/-- If strong Goldbach holds, then for odd `n > 7` the largest `m` with `s(m) = n` is `pq` with
primes `p < q`, `p + q = n - 1`. -/
theorem main : StrongGoldbach → ∀ n : ℕ, 7 < n → Odd n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = n - 1 ∧
      IsGreatest {m : ℕ | 2 ≤ m ∧ s m = n} (p * q) := by
  sorry

end OMA.S_oeis_a152454
