import Mathlib

/-!
# A120355: a(n) = min{k>0: the n-th convergent to e equals m/k! for some m}.

Source: https://oeis.org/A120355
Credit: @Solfanbtc

The convergents of the regular continued fraction of `e` are `p_n / q_n` (offset 0:
`2/1, 3/1, 8/3, 11/4, 19/7, 87/32, …`); `q_n` (A007677) is
`(GenContFract.of (Real.exp 1)).dens n`, an integer. `a(n)` is the least `k > 0` such that the
`n`-th convergent equals `m / k!` for some integer `m`, i.e. the least `k > 0` with `q_n ∣ k!`
(the convergent is in lowest terms): `a(n) = S(q_n)` with `S` the Kempner function A002034, as in
the entry's formula. `P(q)` (A006530) is the largest prime factor of `q`.
Checked with python (exact `q_n` from the partial quotients `2; 1, 2, 1, 1, 4, 1, …` of `e`,
factored with Pollard rho): `S(q_n)` reproduces every term of %S, %T, %U (`a(0..36)`), and
`S(q_n) = P(q_n)` for `6 ≤ n ≤ 36` (it fails at `n = 3, 5`: `q_3 = 4`, `q_5 = 32`).

Conjecture (Chai Wah Wu, 2026, in the entry): for `n > 5`, `a(n) = A006530(A007677(n))`, i.e.
`S(q_n) = P(q_n)`.
-/

namespace OMA.S_oeis_a120355

/-- The Kempner function A002034: the least `m > 0` with `q ∣ m!`. -/
noncomputable def S (q : ℕ) : ℕ := sInf {m : ℕ | 0 < m ∧ q ∣ m.factorial}

/-- For `n > 5`, the Kempner value of the `n`-th convergent denominator of `e` is its largest
prime factor. -/
theorem main : ∀ n : ℕ, 5 < n → ∀ q : ℕ, (q : ℝ) = (GenContFract.of (Real.exp 1)).dens n →
    S q = q.primeFactors.sup id := by
  sorry

end OMA.S_oeis_a120355
