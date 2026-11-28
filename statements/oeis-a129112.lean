import Mathlib

/-!
# A129112: Decimal expansion of constant equal to concatenated semiprimes.

Source: https://oeis.org/A129112
Credit: @Solfanbtc

The constant is `0.4 6 9 10 14 15 21 22 25 …`, the decimal digits of the semiprimes
(`m.primeFactorsList.length = 2`) written one after another in increasing order; `digit i` is its
`(i+1)`-th digit after the decimal point. (`concatDigits n` lists the digits of the first `n`
semiprimes, most significant first; since every semiprime has at least one digit, the first
`i + 1` semiprimes already give digit `i`.) Checked with python: the digits are those of %S.

Question / conjecture (in the entry, Jonathan Vos Post): is this constant normal in base 10, as
Copeland and Erdős showed for the Copeland–Erdős constant? Conjectured yes. Stated: every block
`w` of `k ≥ 1` decimal digits occurs in the expansion with limiting frequency `10^(-k)`, i.e. the
number of `i < N` at which the digits `i, …, i + k - 1` spell `w`, divided by `N`, tends to
`10^(-k)`. As noted in the entry (Charles R Greathouse IV, 2015), this follows from the theorem of
Copeland and Erdős (1946): concatenating an increasing integer sequence that has more than
`x^θ` terms up to `x`, for every `θ < 1` and large `x`, gives a normal number; semiprimes qualify.
-/

namespace OMA.S_oeis_a129112

open Filter Topology

/-- The `j`-th semiprime (`j ≥ 0`): `4, 6, 9, 10, …`. -/
noncomputable def semiprime (j : ℕ) : ℕ := Nat.nth (fun m => m.primeFactorsList.length = 2) j

/-- The digits of the first `n` semiprimes, concatenated, most significant digit first. -/
noncomputable def concatDigits (n : ℕ) : List ℕ :=
  ((List.range n).map fun j => (Nat.digits 10 (semiprime j)).reverse).flatten

/-- The `(i+1)`-th decimal digit of the constant. -/
noncomputable def digit (i : ℕ) : ℕ := (concatDigits (i + 1)).getD i 0

/-- The constant is normal in base 10. -/
theorem main : ∀ k : ℕ, 1 ≤ k → ∀ w : Fin k → ℕ, (∀ j, w j < 10) →
    Tendsto (fun N : ℕ =>
        (((Finset.range N).filter fun i => ∀ j : Fin k, digit (i + j) = w j).card : ℝ) / N)
      atTop (𝓝 ((1 : ℝ) / 10 ^ k)) := by
  sorry

end OMA.S_oeis_a129112
