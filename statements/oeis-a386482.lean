import Mathlib

/-!
# A386482: a(1)=1, a(2)=2; thereafter a(n) is either the greatest number k < a(n-1) not already used such that gcd(k, a(n-1)) > 1, or if no such k exists then a(n) is the smallest number k > a(n-1) not already used such that gcd(k, a(n-1)) > 1.

Source: https://oeis.org/A386482
Credit: @Solfanbtc

Claim (entry comment, Geoffrey Caveney): every positive number appears in the sequence.

Definition (the name). "Not already used" means not among a(1), ..., a(n-1). The statement is
about any `a : ℕ → ℕ` (indices from 1) satisfying the defining rule, which determines a uniquely
(a k > a(n-1) unused with a common factor always exists, e.g. a large multiple of a(n-1), and
a(n-1) ≥ 2 for n ≥ 3). A python run of the rule reproduces the 26 listed terms; its first 20002
terms contain every number below 349.
-/

namespace OMA.S_oeis_a386482

/-- `a` follows the rule of A386482 (indices from 1). -/
def IsA386482 (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ a 2 = 2 ∧ ∀ n, 3 ≤ n →
    let ok := fun k : ℕ => 0 < k ∧ (∀ i, 1 ≤ i → i < n → a i ≠ k) ∧ 1 < Nat.gcd k (a (n - 1))
    ((∃ k, k < a (n - 1) ∧ ok k) ∧ IsGreatest {k | k < a (n - 1) ∧ ok k} (a n)) ∨
    ((¬ ∃ k, k < a (n - 1) ∧ ok k) ∧ IsLeast {k | a (n - 1) < k ∧ ok k} (a n))

theorem main : ∀ a : ℕ → ℕ, IsA386482 a → ∀ m : ℕ, 0 < m → ∃ n, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a386482
