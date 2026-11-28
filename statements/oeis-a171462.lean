import Mathlib

/-!
# A171462: Number of hands a bartender needs to have in order to win at the blind bartender's problem with n glasses in a cycle.

Source: https://oeis.org/A171462
Credit: @Solfanbtc

Claim (entry formula, conjectured by Mats Granvik, 2021, verified up to n = 10000): for n > 1,
a(n) = -n · min_{k=1..n} A191898(n, k)/k.

Definitions.
* a(n): the entry's comment and formula give the value a(n) = n(1 - 1/p) = n - n/p for n > 1,
  where p is the largest prime factor of n (A006530); this is the known solution of the blind
  bartender's problem and is used as the definition here (the game itself is not modelled).
* A191898 (the name): the symmetric array with T(n,1) = T(1,k) = 1, and for n, k ≥ 2,
  T(n,k) = -Σ_{i=1..k-1} T(n-i, k) if n ≥ k, and T(n,k) = -Σ_{i=1..n-1} T(k-i, n) if n < k.
  Every recursive call lowers n + k, so this is a well-founded definition. No closed form for T
  is assumed.
A python check reproduces the listed terms of both sequences and confirms the claim for
2 ≤ n < 200 (the minimum is computed in ℚ).
-/

namespace OMA.S_oeis_a171462

/-- A191898 as a function T(n, k) for n, k ≥ 1 (value 0 outside). -/
def T : ℕ → ℕ → ℤ
  | n, k =>
    if _h : n = 0 ∨ k = 0 then 0
    else if n = 1 ∨ k = 1 then 1
    else if k ≤ n then -((List.range (k - 1)).map fun i => T (n - (i + 1)) k).sum
    else -((List.range (n - 1)).map fun i => T (k - (i + 1)) n).sum
termination_by n k => n + k
decreasing_by all_goals omega

/-- A171462(n) for n > 1: n - n/P(n), P(n) the largest prime factor. -/
def a (n : ℕ) : ℕ := n - n / (n.primeFactorsList.getLastD 1)

theorem main : ∀ n : ℕ, ∀ hn : 1 < n,
    ((a n : ℚ) = -(n : ℚ) * ((Finset.Icc 1 n).image fun k => (T n k : ℚ) / k).min'
      (Finset.image_nonempty.mpr (Finset.nonempty_Icc.mpr (by omega)))) := by
  sorry

end OMA.S_oeis_a171462
