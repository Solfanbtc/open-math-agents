import Mathlib

/-!
# A094846: Records in A001987.

Source: https://oeis.org/A094846
Credit: @Solfanbtc

A001986(n) (`n ≥ 1`): the least prime `r ≡ 3 (mod 8)` such that `Legendre(-r, q) = -1` for every
odd prime `q ≤ p`, where `p` is the `n`-th odd prime (`Nat.nth Nat.Prime n`; the Legendre symbol
at a prime `q` is the Jacobi symbol). A094845 lists the records of A001986, in increasing order
(`19, 43, 67, 163, 222643, …`). A001987(n) is the class number of `ℚ(√-A001986(n))`, and A094846
lists the records of A001987.

`h(D)` is the class number of the quadratic field of discriminant `D`; every term of A094845 is a
prime `≡ 3 (mod 4)`, so `-A094845(n)` is a fundamental discriminant and `h(-A094845(n))` is the
class number of `ℚ(√-A094845(n))`, as in `OeisA38552.classNumberOfDiscriminant` upstream.

Conjecture (Jianing Song, in the entry): `n ↦ h(A094845(n))` is strictly increasing for `n ≥ 4`
(`h = 1` for the first four terms `19, 43, 67, 163`; then `33, 79, 107, 311, 487, …`, which agree
with %S of A094846, checked with python by counting reduced forms). The entry adds that, if true,
`a(n) = h(A094845(n+3))`; this is a consequence, not stated separately.
-/

namespace OMA.S_oeis_a094846

open Polynomial

/-- A001986(n), for `n ≥ 1`. -/
noncomputable def A001986 (n : ℕ) : ℕ :=
  sInf {r : ℕ | r.Prime ∧ r % 8 = 3 ∧
    ∀ q : ℕ, q.Prime → q ≠ 2 → q ≤ Nat.nth Nat.Prime n → jacobiSym (-(r : ℤ)) q = -1}

/-- `r` is a record of A001986 (a value exceeding all earlier values). -/
def IsRecord (r : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ A001986 k = r ∧ ∀ j : ℕ, 1 ≤ j → j < k → A001986 j < r

/-- A094845(n), for `n ≥ 1`: the `n`-th record of A001986. -/
noncomputable def A094845 (n : ℕ) : ℕ := Nat.nth IsRecord (n - 1)

/-- The class number of the quadratic field with discriminant `d`. -/
noncomputable def classNumberOfDiscriminant (d : ℤ) : ℕ :=
  haveI := Classical.dec (Irreducible (X ^ 2 - C (d : ℚ)))
  if h : Irreducible (X ^ 2 - C (d : ℚ)) then
    haveI := Fact.mk h
    NumberField.classNumber (AdjoinRoot (X ^ 2 - C (d : ℚ)))
  else 0

/-- `h(-A094845(n))` is strictly increasing for `n ≥ 4`. -/
theorem main : ∀ n : ℕ, 4 ≤ n →
    classNumberOfDiscriminant (-(A094845 n : ℤ)) <
      classNumberOfDiscriminant (-(A094845 (n + 1) : ℤ)) := by
  sorry

end OMA.S_oeis_a094846
