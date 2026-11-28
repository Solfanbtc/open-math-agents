import Mathlib

/-!
# A118076: Numbers n such that n divides sigma_(2^k)(n), the sum of the 2^k powers of the divisors of n, for all k>0.

Source: https://oeis.org/A118076
Credit: @Solfanbtc

The entry lists 1, 84, 435708, 986076, 1441188, 6066396, 18735444, 78863148 (the numbers below
`10^8` found with `n ∣ σ_{2^k}(n)` for `1 ≤ k ≤ 20`) and says: "Although these numbers have been
tested up to k=20, it is conjectured that n divides sigma_(2^k)(n) for all k>0." `main` states
this for the eight listed numbers.

Status: T. D. Noe (2006, in the entry) explains why this is easy to verify: the residues
`d^(2^k) mod n` are eventually periodic in `k`, and for these `n` the first period ends for
`k < 14`, so divisibility for all `k` follows from a finite check. python3: true for
`1 ≤ k < 60`.
-/

namespace OMA.S_oeis_a118076

/-- The listed terms of A118076. -/
def terms : List ℕ := [1, 84, 435708, 986076, 1441188, 6066396, 18735444, 78863148]

/-- Every listed `n` divides `σ_{2^k}(n)` for all `k ≥ 1`. -/
theorem main : ∀ n ∈ terms, ∀ k : ℕ, 1 ≤ k → n ∣ ArithmeticFunction.sigma (2 ^ k) n := by
  sorry

end OMA.S_oeis_a118076
