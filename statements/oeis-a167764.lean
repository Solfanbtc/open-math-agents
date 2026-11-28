import Mathlib

/-!
# A167764: a(n) is the index k of k-th prime prime(k) in the smallest concatenation "2 3 ... prime(k)" where prime(n+1) is a factor.

Source: https://oeis.org/A167764
Credit: @Solfanbtc

Claim (entry comment): the sequence is infinite, i.e. a(n) is defined for every n ≥ 1: every prime
prime(n+1) (every odd prime) divides some concatenation "2 3 5 ... prime(k)" of the first k primes
(a Smarandache–Wellin number). Note that 2 divides none of them (they all end in an odd digit),
consistent with the offset starting at prime(2) = 3.

Conventions: prime(1) = 2; the concatenation C(k) is built by appending the decimal digits of
prime(k+1) to C(k), with C(1) = 2. A python check reproduces the 24 listed terms
10, 3, 5, 7, 18, 11, 58, 2, ... (e.g. a(2) = 3: 5 divides 235).
-/

namespace OMA.S_oeis_a167764

/-- prime(k), 1-indexed. -/
noncomputable def prime (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- C(k): decimal concatenation of the first k primes (C(0) = 0, C(1) = 2, C(2) = 23, ...). -/
noncomputable def C : ℕ → ℕ
  | 0 => 0
  | k + 1 => C k * 10 ^ (Nat.digits 10 (prime (k + 1))).length + prime (k + 1)

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ prime (n + 1) ∣ C k := by
  sorry

end OMA.S_oeis_a167764
