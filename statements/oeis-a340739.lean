import Mathlib

/-!
# A340739: The stopping time sequence for the 3x+1 function, restricted to its range and adjusted. Each term is the number of iterations of the function until it decreases.

Source: https://oeis.org/A340739
Credit: @Solfanbtc

Claim (entry comment): ultimately every positive integer appears in the stopping time sequence,
and each one appears infinitely many times.

Definitions (entry formula). f(x) = 3x + 1 with all factors 2 removed (odd part of 3x + 1), on
positive odd x. For n ≥ 1, x(n) = 6n + 1 for odd n and 6n - 1 for even n, and a(n) is the least
e ≥ 1 with f^e(x(n)) < x(n). "c appears at n" is stated as: f^c(x(n)) < x(n) and
f^e(x(n)) ≥ x(n) for 1 ≤ e < c (no finiteness of all stopping times is assumed).

Minimal fix: the value 1 never occurs. x(n) ≡ 3 (mod 4), so f(x(n)) = (3x(n)+1)/2 > x(n); the
"adjustment" in the name removes exactly the terms equal to 1. So the claim is stated for every
c ≥ 2: infinitely many n have a(n) = c. A python check reproduces the 31 listed terms; among
n ≤ 2·10^5 the values taken include every c from 2 to 41.
-/

namespace OMA.S_oeis_a340739

/-- The 3x+1 function: odd part of 3x + 1. -/
def f (x : ℕ) : ℕ := (3 * x + 1) / 2 ^ padicValNat 2 (3 * x + 1)

/-- x(n) = 6n + 1 for odd n, 6n - 1 for even n. -/
def x (n : ℕ) : ℕ := if n % 2 = 1 then 6 * n + 1 else 6 * n - 1

/-- The stopping time of x(n) is c. -/
def StopsAt (n c : ℕ) : Prop :=
  f^[c] (x n) < x n ∧ ∀ e : ℕ, 1 ≤ e → e < c → x n ≤ f^[e] (x n)

theorem main : ∀ c : ℕ, 2 ≤ c → {n : ℕ | 1 ≤ n ∧ StopsAt n c}.Infinite := by
  sorry

end OMA.S_oeis_a340739
