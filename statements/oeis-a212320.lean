import Mathlib

/-!
# A212320: Irregular triangle: T(n, k) = k! modulo prime(n), 1<k<prime(n), 1<n.

Source: https://oeis.org/A212320
Credit: @Solfanbtc

Row `n ≥ 2` of the triangle lists `k! mod p` for `p = prime(n)` and `1 < k < p`:
2; 2, 1, 4; 2, 6, 3, 1, 6; 2, 6, 2, 10, 5, 2, 5, 1, 10; ...

Conjecture (OEIS A212320): only the first and second rows (`p = 3` and `p = 5`) have all terms
distinct. (Checked for `n < 10^7` by C. R. Greathouse IV; in Trudgian's terminology, there are
no "socialist primes" other than 5.) We state: the primes `p ≥ 3` for which `k ↦ k! mod p` is
injective on `2 ≤ k < p` are exactly 3 and 5. The bound `p ≥ 3` reflects the source's rows
starting at `n = 2`; for `p = 2` the row is empty and the condition would hold vacuously.

Relation to upstream: `erdos_478` (`|{k! mod p : 1 ≤ k < p}| ~ (1 - 1/e) p`) would only show
that distinctness fails for all sufficiently large `p`, with no explicit bound, so it does not
imply this statement.
-/

namespace OMA.S_oeis_a212320

/-- Conjecture: `p = 3` and `p = 5` are the only primes `p ≥ 3` whose row `k! mod p`
(`1 < k < p`) has distinct terms. -/
theorem main :
    {p : ℕ | p.Prime ∧ 3 ≤ p ∧ Set.InjOn (fun k : ℕ => k.factorial % p) (Set.Ioo 1 p)} = {3, 5} := by
  sorry

end OMA.S_oeis_a212320
