import Mathlib

/-!
# A163511: a(0)=1. a(n) = p(A000120(n)) * Product_{m=1..A000120(n)} p(m)^A163510(n,m), where p(m) is the m-th prime.

Source: https://oeis.org/A163511
Credit: @Solfanbtc

Claim (entry comment, Antti Karttunen, 2023): a(n^k) is never of the form x^k, for any integers
n > 0, k > 1, x ≥ 1. (The entry notes this holds at least for k = 2, 3, 7, 11; the general claim
is stated.)

Definition. The entry gives the equivalent recursion (Karttunen, 2014): a(0) = 1, a(1) = 2,
a(2n) = 2·a(n), a(2n+1) = A003961(a(n)), where A003961 is the prime shift: m = Π p^e ↦
Π nextprime(p)^e. It is used here instead of the run-length description A163510 in the name. In
Lean nextprime(p) for a prime p is `Nat.nth Nat.Prime (Nat.primeCounting p)` (the next prime
after the π(p)-th one). A python run of this recursion reproduces the 25 listed terms
1, 2, 4, 3, 8, 9, 6, 5, 16, 27, ...
-/

namespace OMA.S_oeis_a163511

/-- The prime shift A003961: replace each prime factor by the next prime. -/
noncomputable def shift (m : ℕ) : ℕ :=
  m.factorization.prod fun p e => Nat.nth Nat.Prime (Nat.primeCounting p) ^ e

/-- A163511 via the recursion a(2n) = 2a(n), a(2n+1) = A003961(a(n)). -/
noncomputable def a : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n + 2 => if (n + 2) % 2 = 0 then 2 * a ((n + 2) / 2) else shift (a ((n + 2) / 2))
decreasing_by all_goals omega

theorem main : ∀ n k x : ℕ, 0 < n → 1 < k → 1 ≤ x → a (n ^ k) ≠ x ^ k := by
  sorry

end OMA.S_oeis_a163511
