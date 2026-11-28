import Mathlib

/-!
# A095849: Numbers j where sigma_k(j) increases to a record for all real values of k.

Source: https://oeis.org/A095849
Credit: @Solfanbtc

Here `sigma_k(j) = ∑_{d ∣ j} d^k` for real `k`. A positive integer `j` is in A095849 when, for
every real `k`, `sigma_k(j) > sigma_k(m)` for all `0 < m < j`.

* A002182 (highly composite numbers): `d(j) = sigma_0(j)` is a strict record,
  `d(m) < d(j)` for all `0 < m < j`.
* A095848 (deeply composite numbers): `sigma_k(j)` is a strict record for all sufficiently
  low `k`, i.e. there is a real `K` with `sigma_k(m) < sigma_k(j)` for all `k ≤ K` and all
  `0 < m < j` (as only finitely many `m` are involved, the threshold may be taken uniform in `m`).

Conjecture (J. Lowell, Jun 21 2008): a number is in A095849 if and only if it is in both
A002182 and A095848. The forward direction follows from the definitions (take `k = 0`, and any
`K`); the content is the converse. A python check up to `10^6` (computing A095848 by the
lexicographic order on divisor lists given in its comments) agrees with the listed terms.
-/

namespace OMA.S_oeis_a095849

/-- `sigma_k(n) = ∑_{d ∣ n} d^k` for a real exponent `k`. -/
noncomputable def sigmaR (k : ℝ) (n : ℕ) : ℝ := ∑ d ∈ n.divisors, (d : ℝ) ^ k

/-- A095849: `sigma_k(j)` is a strict record for every real `k`. -/
def IsAllRecord (j : ℕ) : Prop :=
  0 < j ∧ ∀ k : ℝ, ∀ m : ℕ, 0 < m → m < j → sigmaR k m < sigmaR k j

/-- A002182: highly composite numbers. -/
def IsHighlyComposite (j : ℕ) : Prop :=
  0 < j ∧ ∀ m : ℕ, 0 < m → m < j → m.divisors.card < j.divisors.card

/-- A095848: deeply composite numbers, `sigma_k(j)` is a strict record for all sufficiently
low real `k`. -/
def IsDeeplyComposite (j : ℕ) : Prop :=
  0 < j ∧ ∃ K : ℝ, ∀ k : ℝ, k ≤ K → ∀ m : ℕ, 0 < m → m < j → sigmaR k m < sigmaR k j

/-- Conjecture: A095849 is the intersection of A002182 and A095848. -/
theorem main : ∀ j : ℕ, IsAllRecord j ↔ IsHighlyComposite j ∧ IsDeeplyComposite j := by
  sorry

end OMA.S_oeis_a095849
