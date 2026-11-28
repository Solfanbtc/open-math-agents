import Mathlib

/-!
# A178169: Numbers in A178168, sorted.

Source: https://oeis.org/A178169
Credit: @Solfanbtc

Claim (entry comment; also in A178168): all terms are unique, i.e. distinct starting values have
distinct Collatz trajectory products. A178168(n) is the product of the numbers in the Collatz
(3x+1) trajectory of n, including n and the final 1 (e.g. 3, 10, 5, 16, 8, 4, 2, 1 gives 153600).
The entry reports verification for all n < 10^6 and for all 12332052 values with product < 2^1081.

Conventions: C(x) = x/2 for even x, 3x + 1 for odd x. The product is defined when the trajectory
of n reaches 1; if the first arrival at 1 is after k steps, it is Π_{j=0..k} C^j(n). The statement
does not assume the Collatz conjecture: for any m, n ≥ 1 whose trajectories reach 1, equal
products force m = n.
-/

namespace OMA.S_oeis_a178169

/-- The Collatz map. -/
def C (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else 3 * x + 1

/-- The trajectory of n first reaches 1 after exactly k steps. -/
def FirstHit (n k : ℕ) : Prop := C^[k] n = 1 ∧ ∀ j < k, C^[j] n ≠ 1

/-- Product of the trajectory n, C(n), ..., C^k(n). -/
def trajProd (n k : ℕ) : ℕ := ∏ j ∈ Finset.range (k + 1), C^[j] n

theorem main : ∀ m n km kn : ℕ, 1 ≤ m → 1 ≤ n → FirstHit m km → FirstHit n kn →
    trajProd m km = trajProd n kn → m = n := by
  sorry

end OMA.S_oeis_a178169
