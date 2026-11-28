import Mathlib

/-!
# A122535: Smallest prime of a triple of successive primes, where the middle one is the arithmetic mean of the other two.

Source: https://oeis.org/A122535
Credit: @Solfanbtc

With `p_k = Nat.nth Nat.Prime k` (`p_0 = 2`) and gaps `g_k = p_{k+1} - p_k`, the terms of
A122535 are the `p_k` with `g_{k+1} / g_k = 1`: 3, 47, 151, 167, ...

Conjecture (A. Cicuttin, 2016, in the entry): "prime gaps ratios equal to one are less frequent
than those equal to 1/2, 2, 3/2, 2/3, 1/3 and 3". With `C_r(N) = #{k < N : g_{k+1}/g_k = r}`,
`main` reads "less frequent" as: for each of these six ratios `r`, `C_1(N) < C_r(N)` for all
sufficiently large `N`.

python3 (primes below `2·10^7`, i.e. `N ≈ 1.27·10^6`): `C_1 = 39994`, while
`C_{1/2} = 63377`, `C_2 = 63338`, `C_{3/2} = 44212`, `C_{2/3} = 43986`, `C_{1/3} = 41857`,
`C_3 = 41901`; in that range `C_1(N) ≥ C_r(N)` happens last at `N = 5, 2, 240, 4661, 11470` and
`130958` for `r = 1/2, 2, 3/2, 2/3, 1/3, 3`.
-/

namespace OMA.S_oeis_a122535

/-- The prime gap `g_k = p_{k+1} - p_k`. -/
noncomputable def g (k : ℕ) : ℕ := Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k

/-- `C_r(N)`: the number of `k < N` with `g_{k+1} / g_k = r`. -/
noncomputable def C (r : ℚ) (N : ℕ) : ℕ := by
  classical exact ((Finset.range N).filter fun k => ((g (k + 1) : ℚ) / g k) = r).card

/-- Cicuttin's conjecture: the gap ratio 1 is eventually less frequent than each of the ratios
1/2, 2, 3/2, 2/3, 1/3, 3. -/
theorem main : ∀ r ∈ ({1 / 2, 2, 3 / 2, 2 / 3, 1 / 3, 3} : Finset ℚ),
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → C 1 N < C r N := by
  sorry

end OMA.S_oeis_a122535
