import Mathlib

/-!
# A385118: Number of solutions to x^2 + y^2 + z^2 == 3*x*y*z (mod n).

Source: https://oeis.org/A385118
Credit: @Solfanbtc

Claim (entry comment): every solution mod p lifts to an integer solution (the entry cites the
work of Bourgain, Gamburd and Sarnak on the Markoff equation modulo primes).

Stated as: for every prime p and all x, y, z ∈ ℤ/pℤ with x² + y² + z² = 3xyz, there are integers
X, Y, Z with X² + Y² + Z² = 3XYZ whose reductions mod p are x, y, z. (The zero solution lifts to
(0, 0, 0); the nonzero integer solutions are the Markoff triples up to an even number of sign
changes.) A python search, over Markoff triples with entries below 10^30 and their sign and
coordinate permutations, finds integer lifts of every solution mod p for p ≤ 23 and p = 31, 43.
For the other primes up to 59 some residues are not reached within that bound, which reflects
the truncation, not a counterexample.
-/

namespace OMA.S_oeis_a385118

theorem main : ∀ p : ℕ, p.Prime → ∀ x y z : ZMod p, x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z →
    ∃ X Y Z : ℤ, X ^ 2 + Y ^ 2 + Z ^ 2 = 3 * X * Y * Z ∧
      (X : ZMod p) = x ∧ (Y : ZMod p) = y ∧ (Z : ZMod p) = z := by
  sorry

end OMA.S_oeis_a385118
