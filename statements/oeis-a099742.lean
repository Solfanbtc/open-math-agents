import Mathlib

/-!
# A099742: Least number B such that (A001359(n)-B^2)^2+B is also the lesser of larger twin primes, or 0 if no such B exists.

Source: https://oeis.org/A099742
Credit: @Solfanbtc

`A001359(n)` is the `n`-th lesser twin prime `p` (`p` and `p + 2` prime). `a(n)` is the least
`B ≥ 1` such that `q = (p - B²)² + B` is a lesser twin prime larger than `p` (`q > p`, `q` and
`q + 2` prime; "larger" as in the entry's Mathematica program, which starts at `B = 1`),
or `0` if there is no such `B`.

Conjecture (in the entry): no term is zero, i.e. for every lesser twin prime `p` there is such
a `B`. Checked with python: this definition reproduces every term of %S, %T, %U
(`a(1..69)`; e.g. `a(3) = 1`: `(11 - 1)² + 1 = 101`, and `101, 103` are twin primes).
`(p - B²)²` is computed in `ℤ` (here `B²` may exceed `p`); `q` is its value as a natural number.
-/

namespace OMA.S_oeis_a099742

/-- For every lesser twin prime `p` there is `B ≥ 1` such that `q = (p - B²)² + B` satisfies
`q > p` and `q`, `q + 2` are both prime. -/
theorem main : ∀ p : ℕ, p.Prime → (p + 2).Prime →
    ∃ B : ℕ, 1 ≤ B ∧ ∃ q : ℕ, (q : ℤ) = ((p : ℤ) - (B : ℤ) ^ 2) ^ 2 + B ∧
      p < q ∧ q.Prime ∧ (q + 2).Prime := by
  sorry

end OMA.S_oeis_a099742
