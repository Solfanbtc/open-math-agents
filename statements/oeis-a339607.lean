import Mathlib

/-!
# A339607: a(1) = 1, a(n) is the least m not already in the sequence that contains the binary expansion of the binary weight of a(n-1) anywhere within its own binary expansion.

Source: https://oeis.org/A339607
Credit: @Solfanbtc

Claim (entry comment): the sequence is a permutation of the natural numbers (the positive
integers). The entry also records a proof sketch by Michael S. Branicky (Dec 2020): n appears at
or before index 2^n - 1, the first number with binary weight n. The statement is given as the
entry states it.

Definition (the name). The binary weight of k is the number of 1's in its binary expansion
(A000120). "Contains the binary expansion of w anywhere within its own binary expansion" is
contiguous substring containment of the binary digit strings (most significant digit first, no
leading zeros). The statement is about any `a : ℕ → ℕ` (indices from 1) satisfying the rule, which
determines a uniquely (a suitable m always exists, e.g. w·2^j for large j). Distinctness holds by
construction; the claim is that every positive integer occurs. A python run reproduces the 26
listed terms, and its first 3001 terms contain every number below 2000.
-/

namespace OMA.S_oeis_a339607

/-- Binary digit string, most significant digit first. -/
def bin (k : ℕ) : List ℕ := (Nat.digits 2 k).reverse

/-- Binary weight (A000120). -/
def wt (k : ℕ) : ℕ := (Nat.digits 2 k).sum

/-- `a` follows the rule of A339607 (indices from 1). -/
def IsA339607 (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ ∀ n, 2 ≤ n → IsLeast
    {m : ℕ | 0 < m ∧ (∀ i, 1 ≤ i → i < n → a i ≠ m) ∧ bin (wt (a (n - 1))) <:+: bin m} (a n)

theorem main : ∀ a : ℕ → ℕ, IsA339607 a → ∀ m : ℕ, 0 < m → ∃ n, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a339607
