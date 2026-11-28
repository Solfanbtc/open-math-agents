import Mathlib

/-!
# A174162: a(1) = 2. Let k >= 1 be the minimal integer such that 2*k*a(n-1) + 1 has at least one prime divisor which is not already in the sequence. Then a(n) is the smallest such divisor.

Source: https://oeis.org/A174162 (Vladimir Shevelev; OEIS Foundation, CC BY-SA 4.0).
Credit: @Solfanbtc

Conjectures (OEIS): 1) The sequence is a permutation of prime numbers; 2) k = k(n) runs all
positive integers.

Formalization notes.
* The sequence a (offset 1) and the multipliers k(n) (n ≥ 2) are given by their specification:
  a(1) = 2; for n ≥ 2, k(n) is the least k ≥ 1 such that 2·k·a(n-1) + 1 has a prime divisor not
  among a(1), ..., a(n-1), and a(n) is the least such prime divisor. Such a k exists (the numbers
  2k·a(n-1) + 1 are not all products of finitely many given primes), so the specification
  determines a and k uniquely.
* Conjecture 1: n ↦ a(n), n ≥ 1, is a bijection onto the primes (injectivity holds by
  construction). Conjecture 2: every positive integer is k(n) for some n ≥ 2.
* Python: the definition reproduces the 56 listed terms; the k(n) for n ≤ 56 take the values
  1, ..., 5.
-/

namespace OMA.S_oeis_a174162

/-- q is a prime not among a(1), ..., a(n-1). -/
def NewPrime (a : ℕ → ℕ) (n q : ℕ) : Prop := q.Prime ∧ ∀ i, 1 ≤ i → i < n → a i ≠ q

/-- The specification of A174162 together with its multipliers k. -/
def IsA174162 (a k : ℕ → ℕ) : Prop :=
  a 1 = 2 ∧ ∀ n, 2 ≤ n →
    1 ≤ k n ∧
    (∀ j, 1 ≤ j → j < k n → ∀ q, NewPrime a n q → ¬ q ∣ 2 * j * a (n - 1) + 1) ∧
    NewPrime a n (a n) ∧ a n ∣ 2 * k n * a (n - 1) + 1 ∧
    ∀ q, NewPrime a n q → q ∣ 2 * k n * a (n - 1) + 1 → a n ≤ q

theorem main : ∀ a k : ℕ → ℕ, IsA174162 a k →
    Set.BijOn a {n | 1 ≤ n} {p | p.Prime} ∧ ∀ m, 1 ≤ m → ∃ n, 2 ≤ n ∧ k n = m := by
  sorry

end OMA.S_oeis_a174162
