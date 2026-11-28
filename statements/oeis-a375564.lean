import Mathlib

/-!
# A375564: a(1) = 1, a(2) = 2; for n > 2, a(n) is the smallest unused positive number that is coprime to a(n-1) if a(n-1) is prime, otherwise a(n) shares a factor with a(n-1).

Source: https://oeis.org/A375564
Credit: @Solfanbtc

Claims (entry comment, Scott R. Shannon), stated together:
* the sequence is a permutation of the positive integers (conjectured there; the entry later
  records it as a theorem, with proof by N. J. A. Sloane, Sep/Oct 2024);
* there are infinitely many fixed points a(n) = n ("it is likely there are infinitely many").

Definition (the name). "Unused" means not among a(1..n-1); for n > 2, a(n) is the least such
positive m with gcd(m, a(n-1)) = 1 if a(n-1) is prime, and with gcd(m, a(n-1)) > 1 otherwise. The
statement is about any `a : ℕ → ℕ` (indices from 1) satisfying the rule, which determines a
uniquely (suitable m always exist). Distinctness holds by construction, so "permutation" is the
claim that every positive integer occurs. A python run reproduces the 26 listed terms and the
fixed points 1, 2, 3, 4, 15, 51, 63, 363, 437 quoted in the entry.
-/

namespace OMA.S_oeis_a375564

/-- `a` follows the rule of A375564 (indices from 1). -/
def IsA375564 (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ a 2 = 2 ∧ ∀ n, 3 ≤ n → IsLeast
    {m : ℕ | 0 < m ∧ (∀ i, 1 ≤ i → i < n → a i ≠ m) ∧
      (if (a (n - 1)).Prime then Nat.gcd m (a (n - 1)) = 1 else 1 < Nat.gcd m (a (n - 1)))} (a n)

theorem main : ∀ a : ℕ → ℕ, IsA375564 a →
    (∀ m : ℕ, 0 < m → ∃ n, 1 ≤ n ∧ a n = m) ∧ {n : ℕ | 1 ≤ n ∧ a n = n}.Infinite := by
  sorry

end OMA.S_oeis_a375564
