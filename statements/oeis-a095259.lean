import Mathlib

/-!
# A095259: Smallest m such that A095258(m) = n.

Source: https://oeis.org/A095259
Credit: @Solfanbtc

A095258: `b(1) = 1`, and `b(n+1)` is the smallest divisor of `2 + b(1) + ... + b(n)` not occurring
earlier. Such a divisor always exists (`2 + b(1) + ... + b(n)` itself exceeds every earlier
term), so `b` is well defined and injective. A095259 is `a(n) = ` the smallest `m` with
`b(m) = n`.

The conjecture (comments of A095259 and A095258, Reinhard Zumkeller): `b` is a permutation of
the positive integers, with inverse `a`: `a(b(n)) = b(a(n)) = n`. Since `b` is injective, this
amounts to every positive integer occurring in `b`, which is what is stated. The definition
reproduces all terms of A095258 %S, %T, %U, and its inverse gives all terms of A095259.
-/

namespace OMA.S_oeis_a095259

/-- The smallest divisor of `2 + sum prev` not in `prev` (all divisors are at most that sum). -/
def nextTerm (prev : List ℕ) : ℕ :=
  ((List.range (prev.sum + 3)).find? fun d => d ∣ prev.sum + 2 ∧ d ∉ prev).getD 0

/-- `terms n = [b(n), ..., b(1)]`. -/
def terms : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | (n + 2) => nextTerm (terms (n + 1)) :: terms (n + 1)

/-- `b m` is the `m`-th term of A095258 (offset 1). -/
def b (m : ℕ) : ℕ := (terms m).headD 0

/-- Conjecture: A095258 contains every positive integer (so it is a permutation of the
positive integers, with inverse A095259). -/
theorem main : ∀ n : ℕ, 0 < n → ∃ m : ℕ, 0 < m ∧ b m = n := by
  sorry

end OMA.S_oeis_a095259
