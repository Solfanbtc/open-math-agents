import Mathlib

/-!
# A205827: Primes prime(k) corresponding to the records in the sequence (prime(k+1)/prime(k))^k.

Source: https://oeis.org/A205827 (conjecture by Farideh Firoozbakht, May 07 2012; OEIS
Foundation, CC BY-SA 4.0). Related: A111870 (primes p with a prime gap q - p of record merit,
where q is the next prime and the merit of the gap is (q - p)/log p).
Credit: @Solfanbtc

Conjecture (OEIS comment): "Probably A111870 is this sequence with the exception of the term
a(4) = 23." Donovan Johnson checked a(n) = A111870(n-1) for 5 ≤ n ≤ 28.

Formalization notes.
* prime(k) is the k-th prime (prime(1) = 2), i.e. `Nat.nth Nat.Prime (k - 1)`.
* A205827 is the set of prime(k), k ≥ 1, such that (prime(k+1)/prime(k))^k is a strict record:
  larger than (prime(j+1)/prime(j))^j for every 1 ≤ j < k (the example marks 1.500, 2.777,
  6.098, 8.054 as the first records).
* A111870 is the set of primes p = prime(k) whose gap has a strict record merit:
  (prime(k+1) - prime(k))/log prime(k) is larger than the merit of every smaller prime.
  `Real.log` is the natural logarithm.
* Both sequences are increasing, so "A111870 is A205827 without the term 23" is the set
  equality A205827 = A111870 ∪ {23}. (23 is a term of A205827, as its data shows, and not of
  A111870, since 6/log 23 < 4/log 7.)
* A python computation over the primes below 3·10^7 finds the first 16 terms of each sequence,
  in agreement with the data, and the symmetric difference {23}.
-/

namespace OMA.S_oeis_a205827

/-- prime(k), the k-th prime, for k ≥ 1. -/
noncomputable def prime (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- (prime(k+1)/prime(k))^k. -/
noncomputable def ratioPow (k : ℕ) : ℝ := ((prime (k + 1) : ℝ) / (prime k : ℝ)) ^ k

/-- Merit of the gap after prime(k): (prime(k+1) - prime(k))/log prime(k). -/
noncomputable def merit (k : ℕ) : ℝ :=
  ((prime (k + 1) : ℝ) - (prime k : ℝ)) / Real.log (prime k : ℝ)

/-- The terms of A205827. -/
def A205827 : Set ℕ :=
  {p | ∃ k, 1 ≤ k ∧ p = prime k ∧ ∀ j, 1 ≤ j → j < k → ratioPow j < ratioPow k}

/-- The terms of A111870. -/
def A111870 : Set ℕ :=
  {p | ∃ k, 1 ≤ k ∧ p = prime k ∧ ∀ j, 1 ≤ j → j < k → merit j < merit k}

theorem main : A205827 = A111870 ∪ {23} := by
  sorry

end OMA.S_oeis_a205827
