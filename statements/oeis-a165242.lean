import Mathlib

/-!
# A165242: The larger member of the n-th twin prime pair, modulo 8.

Source: https://oeis.org/A165242 (OEIS Foundation, CC BY-SA 4.0). Reference: J. Hatley,
"On the Rank of the Elliptic Curve y^2 = x(x-p)(x-2)", arXiv:0909.1614 (2009), page 2.
Credit: @Solfanbtc

Conjecture (OEIS, from [Hatley]): Let E_p be the elliptic curve defined by y^2 = x(x-p)(x-2)
where p and p-2 are twin primes. Then Rank(E_p) = 0 if p == 7 (mod 8), 1 if p == 3,5 (mod 8),
2 if p == 1 (mod 8).

Formalization notes.
* p is the larger member of the twin prime pair (p - 2 and p both prime), as in the sequence's
  name; the smallest case is p = 5.
* E_p over ℚ is the Weierstrass curve y^2 = x^3 - (p+2) x^2 + 2p x (the expansion of
  x(x-p)(x-2)); its roots 0, 2, p are distinct, so it is an elliptic curve.
* The rank is `Module.finrank ℤ` of the group of rational points (Mordell–Weil), as in
  FormalConjectures/Wikipedia/EllipticCurveRank.lean.
* p is odd, so p mod 8 is 1, 3, 5 or 7, and the statement gives the conjectured rank in each
  case. (The hypothesis 2 < p is implied by the primality of p - 2 and is kept for clarity.)
-/

namespace OMA.S_oeis_a165242

open Module

/-- E_p : y^2 = x(x - p)(x - 2) over ℚ. -/
def E (p : ℕ) : WeierstrassCurve.Affine ℚ :=
  { a₁ := 0, a₂ := -((p : ℚ) + 2), a₃ := 0, a₄ := 2 * (p : ℚ), a₆ := 0 }

/-- The rank of E_p over ℚ. -/
noncomputable def rank (p : ℕ) : ℕ := finrank ℤ (E p).Point

theorem main : ∀ p : ℕ, p.Prime → (p - 2).Prime → 2 < p →
    (p % 8 = 7 → rank p = 0) ∧ (p % 8 = 3 ∨ p % 8 = 5 → rank p = 1) ∧
    (p % 8 = 1 → rank p = 2) := by
  sorry

end OMA.S_oeis_a165242
