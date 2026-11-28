import Mathlib

/-!
# A097588: a(n)=floor(P(k)/P(n)) with P(k)=lesser Fortunate numbers for P(n)# (A055211).

Source: https://oeis.org/A097588
Credit: @Solfanbtc

For `n ≥ 2` let `p_n` be the `n`-th prime and `p_n#` the product of the first `n` primes. The
lesser Fortunate number `F(n)` (A055211) is the least `m > 1` such that `p_n# - m` is prime, and
`a(n) = floor(F(n) / p_n)` (offset 2).

Conjecture (entry comment): `a(n) < 8` for all `n ≥ 2`.

Since `floor(F(n)/p_n) < 8` iff `F(n) < 8 p_n`, and `F(n)` is the least admissible `m`, the
conjecture says exactly that for every `n ≥ 2` some `m` with `1 < m < 8 p_n` makes `p_n# - m`
prime. This is the form stated, so no default value of an infimum is involved. (`m < p_n#` holds
automatically, since natural subtraction gives `0` otherwise, which is not prime.)
Conventions as in the sibling statement A055211: `p_n# = primorial p_n`, `p_n = Nat.nth
Nat.Prime (n - 1)`. A python check reproduces the 84 terms of %S, %T, %U (maximum 3).
-/

namespace OMA.S_oeis_a097588

/-- The `n`-th prime `p_n` (`n ≥ 1`). -/
noncomputable def p (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- The `n`-th primorial `p_n#`. -/
noncomputable def P (n : ℕ) : ℕ := primorial (p n)

/-- Conjecture: the lesser Fortunate number of `p_n#` is less than `8 p_n`, i.e.
`floor(F(n)/p_n) < 8`, for all `n ≥ 2`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∃ m : ℕ, 1 < m ∧ m < 8 * p n ∧ (P n - m).Prime := by
  sorry

end OMA.S_oeis_a097588
