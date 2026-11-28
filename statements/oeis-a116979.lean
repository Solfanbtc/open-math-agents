import Mathlib

/-!
# A116979: Number of distinct representations of primorials as the sum of two primes.

Source: https://oeis.org/A116979
Credit: @Solfanbtc

`P(n)` is the `n`-th primorial A002110 (product of the first `n` primes; only `n ≥ 1` is used,
Mathlib's `primorial m` being the product of the primes `≤ m`), and
`g(m)` is the number of unordered representations `m = p + q` with `p ≤ q` primes. A116979 is
`a(n) = g(P(n))` (offset 0): 0, 0, 1, 3, 19, 114, ...

T. D. Noe's comment (2006, in the entry): "The primorials produce maximal values of the function
g in the following sense: the basic shape of the function g is `k x / log(x)^2` and each primorial
requires a larger value of `k` than the previous one." That is, with
`k(m) = g(m) log(m)^2 / m`, the values `k(P(n))` increase strictly with `n`. From the 13 listed
terms, `k(P(n))` = 0, 0.535, 1.157, 2.587, 2.960, 3.203, 3.212, 3.313, 3.387, 3.451, 3.524, 3.587
for `n = 1, ..., 12`. `main` states the strict increase for all `n ≥ 1`. (For a primorial
`P ≥ 6`, `2 + (P - 2)` is not a representation, as `P - 2` is even and `> 2`.)
-/

namespace OMA.S_oeis_a116979

/-- The `n`-th primorial A002110. -/
noncomputable def P (n : ℕ) : ℕ := primorial (Nat.nth Nat.Prime (n - 1))

/-- `g(m)`: the number of representations `m = p + q` with primes `p ≤ q`. -/
def g (m : ℕ) : ℕ :=
  ((Finset.range (m + 1)).filter fun p => p.Prime ∧ (m - p).Prime ∧ p ≤ m - p).card

/-- `k(m) = g(m) log(m)^2 / m`. -/
noncomputable def k (m : ℕ) : ℝ := g m * Real.log m ^ 2 / m

/-- Noe's observation: each primorial needs a larger constant `k` than the previous one. -/
theorem main : ∀ n : ℕ, 1 ≤ n → k (P n) < k (P (n + 1)) := by
  sorry

end OMA.S_oeis_a116979
