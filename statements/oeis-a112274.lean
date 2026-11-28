import Mathlib

/-!
# A112274: Expansion of k(q) = r(q) * r(q^2)^2 in powers of q where r() is the Rogers-Ramanujan continued fraction.

Source: https://oeis.org/A112274
Credit: @Solfanbtc

By the product formula in the entry, the g.f. is
`∑_{n ≥ 1} a(n) x^n = x ∏_{k ≥ 1} (1 - x^k)^(e(k))`, where `e(k)` depends on `k mod 10`:
`e = 1` for `k ≡ 1, 2, 8, 9`, `e = -1` for `k ≡ 3, 4, 6, 7`, `e = 0` for `k ≡ 0, 5 (mod 10)`
(this is the PARI program of the entry). The factors with `k > n - 1` do not affect the
coefficient of `x^n`, so `a(n)` is the coefficient of `x^(n-1)` in the finite product over
`k ≤ n`, computed in `ℚ⟦X⟧` (where `1 - X^k` is invertible). Data: 1, -1, -1, 2, 0, -2, 2, ...;
python3 reproduces the 71 listed terms and the partial sums 1, 0, -1, 1, 1, -1, 1, 2, ...

Conjecture (J. Vos Post, 2005, in the entry): `(a(1) + ⋯ + a(n)) / n → 0`.
Numerically this looks false: python3 gives partial sums -718 at `n = 100`, about `-1.25·10^9` at
`n = 500` and `-1.6·10^26` at `n = 3000` (the coefficients grow roughly like `exp(c √n)`).
It is stated here as written.
-/

namespace OMA.S_oeis_a112274

open PowerSeries Filter Topology

/-- The exponent of `1 - x^k` in the product. -/
def e (k : ℕ) : ℤ := [0, 1, 1, -1, -1, 0, -1, -1, 1, 1].getD (k % 10) 0

/-- The factor `(1 - X^k)^(e k)` in `ℚ⟦X⟧`. -/
noncomputable def factor (k : ℕ) : PowerSeries ℚ :=
  if e k = 1 then 1 - X ^ k else if e k = -1 then (1 - X ^ k)⁻¹ else 1

/-- A112274(n), `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℚ := coeff (n - 1) (∏ k ∈ Finset.Icc 1 n, factor k)

/-- Conjecture: the partial sums of A112274 are `o(n)`. -/
theorem main :
    Tendsto (fun n : ℕ => ((∑ i ∈ Finset.Icc 1 n, a i : ℚ) : ℝ) / n) atTop (𝓝 0) := by
  sorry

end OMA.S_oeis_a112274
