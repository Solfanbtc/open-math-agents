import Mathlib

/-!
# A158092: Number of solutions to +- 1 +- 2^2 +- 3^2 +- 4^2 +- ... +- n^2 = 0.

Source: https://oeis.org/A158092
Credit: @Solfanbtc

Claim (entry formula, conjectured by D. Andrica and E. J. Ionascu; noted by Jonathan Sondow):
a(n) = 2^n·√(10/(π n^5))·(1 + o(1)) as n → ∞ with n ≡ -1 or 0 (mod 4). (For n ≡ 1, 2 (mod 4),
a(n) = 0 by parity.)

Definitions: a(n) is the number of sign vectors (ε_1, ..., ε_n) ∈ {±1}^n with Σ ε_k k² = 0,
encoded as functions Fin n → Bool. The limit is taken along n → ∞ restricted to n ≡ 0, 3 (mod 4),
as the filter `atTop ⊓ 𝓟 {n | n % 4 = 0 ∨ n % 4 = 3}`. A python check reproduces the 24 listed
terms, and the ratio a(n) / (2^n √(10/(π n^5))) is 0.967, 0.976, 0.984, 0.988 at n = 40, 80,
120, 160.
-/

namespace OMA.S_oeis_a158092

/-- A158092(n): sign choices with Σ ±k² = 0. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter fun s : Fin n → Bool =>
    ∑ k : Fin n, (if s k then 1 else -1) * ((k.val + 1 : ℤ) ^ 2) = 0).card

theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (2 ^ n * Real.sqrt (10 / (Real.pi * (n : ℝ) ^ 5))))
      (Filter.atTop ⊓ Filter.principal {n : ℕ | n % 4 = 0 ∨ n % 4 = 3}) (nhds 1) := by
  sorry

end OMA.S_oeis_a158092
