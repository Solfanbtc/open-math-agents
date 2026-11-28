import Mathlib

/-!
# A156284: From every interval (2^(m-1), 2^m), m >= 3, we remove primes p for which 2^m-p is a prime that was not removed for smaller values of m; the sequence gives all remaining odd primes.

Source: https://oeis.org/A156284
Credit: @Solfanbtc

Claims (entry comment, Vladimir Shevelev), stated together:
1. powers of 2 are not expressible as sums of two primes from this sequence;
2. if A(x) counts the terms ≤ x, then A(x) = π(x) - O(x/log²x), i.e. π(x) - A(x) ≤ C·x/(log x)²
   for some C and all large x.
(The rest of the comment is a heuristic remark about approaches to Goldbach, not a precise claim.)

Definition (the name). An odd prime p < 4 (p = 3) is never removed. An odd prime p > 4 lies in a
unique interval (2^(m-1), 2^m) with m = ⌊log₂ p⌋ + 1 ≥ 3. It is removed exactly when q = 2^m - p is
a prime that was not removed itself; q < 2^(m-1) < p, so this is a well-founded recursion, computed
along p. A python run reproduces the 21 listed terms, and (π(x) - A(x))·(log x)²/x is 1.97, 1.75,
1.66, 1.60 at x = 2^10, 2^14, 2^18, 2^21.
-/

namespace OMA.S_oeis_a156284

/-- `flags n = [t(0), ..., t(n)]`, `t(p)` = "p is a term" (a remaining odd prime). -/
def flags : ℕ → List Bool
  | 0 => [false]
  | n + 1 =>
    let l := flags n
    let p := n + 1
    let q := 2 ^ (Nat.log 2 p + 1) - p
    l ++ [decide (p.Prime ∧ p % 2 = 1 ∧ (p < 4 ∨ ¬ (q.Prime ∧ l.getD q false = true)))]

/-- p is a term of A156284. -/
def InSeq (p : ℕ) : Prop := (flags p).getD p false = true

instance : DecidablePred InSeq := fun p => by unfold InSeq; infer_instance

/-- A(x): number of terms ≤ x. -/
def A (x : ℕ) : ℕ := ((Finset.range (x + 1)).filter InSeq).card

theorem main :
    (∀ m p q : ℕ, InSeq p → InSeq q → p + q ≠ 2 ^ m) ∧
    ∃ C : ℝ, ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
      (Nat.primeCounting x : ℝ) - A x ≤ C * x / Real.log x ^ 2 := by
  sorry

end OMA.S_oeis_a156284
