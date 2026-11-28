import Mathlib

/-!
# A166549: The number of halving steps of the Collatz 3x+1 map to reach 1 starting from 2n-1.

Source: https://oeis.org/A166549
Credit: @Solfanbtc

Claim (entry formula): a(n) = ⌈log₂((2n-1)·3^A075680(n))⌉, where A075680(n) is the number of
tripling (3x+1) steps of the trajectory of 2n-1 to 1.

Conventions. The Collatz map is C(x) = x/2 for even x and 3x + 1 for odd x. a(n) and A075680(n)
are defined when the trajectory of 2n - 1 reaches 1; the statement is for those n (it does not
assume the Collatz conjecture). If the first arrival at 1 is after k steps, the halving and
tripling counts are the numbers of even and odd values among the first k iterates. ⌈log₂ y⌉ for
an integer y ≥ 1 is `Nat.clog 2 y`, the least e with y ≤ 2^e. A python check confirms the claim
for 1 ≤ n < 3·10^5 and reproduces the listed terms 0, 5, 4, 11, 13, 10, 7, ...
-/

namespace OMA.S_oeis_a166549

/-- The Collatz map. -/
def C (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else 3 * x + 1

/-- Halving steps among the first k iterates from x. -/
def halvings (x k : ℕ) : ℕ := ((Finset.range k).filter fun j => C^[j] x % 2 = 0).card

/-- Tripling steps among the first k iterates from x. -/
def triplings (x k : ℕ) : ℕ := ((Finset.range k).filter fun j => C^[j] x % 2 = 1).card

theorem main : ∀ n k : ℕ, 1 ≤ n → C^[k] (2 * n - 1) = 1 → (∀ j < k, C^[j] (2 * n - 1) ≠ 1) →
    halvings (2 * n - 1) k = Nat.clog 2 ((2 * n - 1) * 3 ^ triplings (2 * n - 1) k) := by
  sorry

end OMA.S_oeis_a166549
