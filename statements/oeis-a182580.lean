import Mathlib

/-!
# A182580: Position of first occurrence of n in A182576.

Source: https://oeis.org/A182580
Credit: @Solfanbtc

Claim (entry comment): for k > 12, a(2k) = a(2k-1) + 1.

Definitions. A182576(m) is the number of 1's in the Zeckendorf representation of m², i.e. the
number of terms of `Nat.zeckendorf (m^2)`. a(n) is the least m ≥ 0 with A182576(m) = n, defined as
`sInf`. Every value seems to occur, and the statement a(2k) = a(2k-1) + 1 with `sInf` also forces
both values to occur, since `sInf ∅ = 0` would give 0 = 1. A python check reproduces the 19
listed terms 0, 1, 2, 5, 11, 27, ..., 9349, and finds a(26) = 439204 = a(25) + 1 and
a(28) = 1149851 = a(27) + 1 (the cases k = 13, 14), searching m < 3·10^6.
-/

namespace OMA.S_oeis_a182580

/-- A182576(m): number of terms in the Zeckendorf representation of m². -/
def A182576 (m : ℕ) : ℕ := (Nat.zeckendorf (m ^ 2)).length

/-- A182580(n): position of the first occurrence of n in A182576. -/
noncomputable def a (n : ℕ) : ℕ := sInf {m : ℕ | A182576 m = n}

theorem main : ∀ k : ℕ, 12 < k → a (2 * k) = a (2 * k - 1) + 1 := by
  sorry

end OMA.S_oeis_a182580
