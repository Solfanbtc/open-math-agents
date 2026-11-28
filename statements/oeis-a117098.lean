import Mathlib

/-!
# A117098: Numbers k such that nextprime(5*k)<5*nextprime(k) (if p is prime then nextprime(p)=p).

Source: https://oeis.org/A117098
Credit: @Solfanbtc

`f(x)` is the least prime `≥ x` (so `f(p) = p` for `p` prime). For a prime `p`, M. Bouayoun's
comment defines `A(p) = {n : f(p n) < f(p) f(n)}` and `B(p) = {n : f(p n) > f(p) f(n)}`
(A117098 is `A(5)`; python3 reproduces its data). For `n ≥ 1` exactly one of the two holds, as
`f(p) f(n)` is composite and `f(p n)` is prime.

Conjecture (in the entry): "when p → ∞, A(p) = all composite positive integers; when p → ∞,
B(p) = all prime numbers", read as the pointwise limit of sets over primes `p`: every composite
`n` lies in `A(p)` for all large primes `p`, and every prime `n` lies in `B(p)` for all large `p`.

Minimal fixes and remarks:
* `n = 1` is in `A(p)` for every prime `p` (`f(p) = p < 2p = f(p) f(1)`), so the limit of `A(p)`
  is the set of composites together with 1; `main` states it for all `n ≥ 1` that are not prime.
* The entry also asserts that `A(q) ⊆ A(p)` for primes `q < p`. That is false (python3: `18` is
  in `A(2)`, as `f(36) = 37 < 38`, but not in `A(3)`, as `f(54) = 59 > 57`; there are 51 such
  pairs `q < p < 400` with a witness `n < 1000`), so it is not part of `main`.
* For prime `n`, `f(p n) > p n = f(p) f(n)` for every `p`, so that half is immediate; for
  composite `n` the claim follows from the prime number theorem (a prime in `(pn, p(n+1))` for
  large `p`). It is stated here as the entry gives it.
-/

namespace OMA.S_oeis_a117098

/-- `f(x)`: the least prime `≥ x`. -/
def f (x : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes x)

/-- `n ∈ A(p)`: `f(p n) < f(p) f(n)`. -/
def InA (p n : ℕ) : Prop := f (p * n) < f p * f n

/-- `n ∈ B(p)`: `f(p n) > f(p) f(n)`. -/
def InB (p n : ℕ) : Prop := f p * f n < f (p * n)

/-- Bouayoun's conjecture: as `p → ∞` over primes, `A(p)` tends to the non-primes `n ≥ 1` and
`B(p)` to the primes. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → ¬ n.Prime → ∃ P : ℕ, ∀ p : ℕ, p.Prime → P ≤ p → InA p n) ∧
    (∀ n : ℕ, n.Prime → ∃ P : ℕ, ∀ p : ℕ, p.Prime → P ≤ p → InB p n) := by
  sorry

end OMA.S_oeis_a117098
