import Mathlib

/-!
# A153303: G.f.: cm4(x)^4 = Sum_{n>=0} a(n)*x^(4n)/(4n)!, where cm4(x) is defined by A153300.

Source: https://oeis.org/A153303
Credit: @Solfanbtc

`cm4` and `sm4` (A153300, A153301; P. D. Hanna) are the formal power series with
`cm4(0) = 1`, `sm4(0) = 0`, `cm4' = sm4^3` and `sm4' = cm4^3` (the entry's PARI program computes
`cm4 = 1 + ∫(∫ cm4^3)^3`, i.e. exactly this system); this system has a unique solution in `ℚ⟦x⟧`,
determined coefficient by coefficient. `a(n) = (4n)! [x^(4n)] cm4(x)^4`: 1, 24, 24192, 140507136, ...

Conjecture (OEIS A153303): `a(n) / 2^(4n-1)` is an odd integer for `n > 0`.
We state it for every solution `(C, S)` of the system in `ℚ⟦X⟧` (there is exactly one), as:
`a(n) = 2^(4n-1) m` for some odd integer `m`.
Python3 (exact rationals, Picard iteration to full precision) reproduces the 9 listed terms and
confirms the claim for `0 < n < 40`.
-/

namespace OMA.S_oeis_a153303

open PowerSeries

/-- Conjecture: for the solution `C = cm4`, `S = sm4` of `C' = S^3`, `S' = C^3`, `C(0) = 1`,
`S(0) = 0`, every `a(n) = (4n)! [x^(4n)] C^4` with `n > 0` is `2^(4n-1)` times an odd integer. -/
theorem main : ∀ C S : ℚ⟦X⟧, constantCoeff C = 1 → constantCoeff S = 0 →
    PowerSeries.derivative ℚ C = S ^ 3 → PowerSeries.derivative ℚ S = C ^ 3 →
    ∀ n : ℕ, 0 < n → ∃ m : ℤ, Odd m ∧
      ((4 * n).factorial : ℚ) * coeff (4 * n) (C ^ 4) = 2 ^ (4 * n - 1) * m := by
  sorry

end OMA.S_oeis_a153303
