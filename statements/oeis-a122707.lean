import Mathlib

/-!
# A122707: Smallest prime equal to the sum of squares of 8 consecutive primes divided by 2^n, or 1 if such a prime does not exist.

Source: https://oeis.org/A122707
Credit: @Solfanbtc

With `p_i = Nat.nth Nat.Prime i` (`p_0 = 2`), `a(n)` is the smallest prime `q` with
`p_k² + p_{k+1}² + … + p_{k+7}² = 2^n · q` for some `k`, or `1` if there is none (`a(0) = a(1) =
a(2) = 1`, as explained in the entry). Checked with python: this reproduces `a(3..19)` of %S, %T
(the first `k` that works gives the smallest `q`, the sums increasing with `k`).

Conjecture (Alexander Adamchuk, in the entry): `a(n) > 1` exists for all `n > 2`, i.e. for every
`n ≥ 3` some sum of squares of 8 consecutive primes is `2^n` times a prime.
-/

namespace OMA.S_oeis_a122707

/-- For every `n ≥ 3`, some sum of squares of 8 consecutive primes is `2^n` times a prime. -/
theorem main : ∀ n : ℕ, 3 ≤ n → ∃ k q : ℕ, q.Prime ∧
    ∑ i ∈ Finset.range 8, (Nat.nth Nat.Prime (k + i)) ^ 2 = 2 ^ n * q := by
  sorry

end OMA.S_oeis_a122707
