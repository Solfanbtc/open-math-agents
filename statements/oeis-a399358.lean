import Mathlib

/-!
# A399358: Primes p > 3 such that the elliptic curve y^2 = x^3 + 7 over GF(p) has a prime number of points (including the point at infinity).

Source: https://oeis.org/A399358 (OEIS Foundation, CC BY-SA 4.0).
Credit: @Solfanbtc

Conjecture (OEIS): "Heuristically (Koblitz-Zywina conjecture), the sequence is infinite, with
about C*x/log(x)^2 terms <= x, C = 0.505...; there are 5670 terms below 2*10^6 versus about 5665
predicted. Infinitude is not known."

Formalization notes.
* The number of points is the number of affine solutions (x, y) ∈ GF(p)^2 of y^2 = x^3 + 7, plus
  one for the point at infinity. The curve is elliptic for primes p ∉ {2, 3, 7} (the entry:
  "7 is not a term (the curve is singular mod 7)"), so terms are primes p > 3, p ≠ 7, with a
  prime number of points. (At p = 7 the count is 8, so excluding 7 changes nothing.)
* The heuristic prediction, stated as the conjecture: the set of terms is infinite, and the
  number of terms ≤ x is asymptotic to C x/(log x)^2 for the constant C = 0.505... of the
  entry. Such an asymptotic determines C uniquely, so we state it for some C with
  0.505 ≤ C < 0.506, matching the digits given.
* Lean #eval of the definition lists the primes below 1000 that are terms: 13, 43, 61, 67, 79,
  97, 127, 163, 211, 349, 397, 433, 547, 577, 733, 823, 907, 967, 991, the listed data.
-/

namespace OMA.S_oeis_a399358

open Asymptotics Filter

/-- The number of points of y^2 = x^3 + 7 over GF(p), including the point at infinity. -/
def pointCount (p : ℕ) [NeZero p] : ℕ :=
  ((Finset.univ : Finset (ZMod p × ZMod p)).filter fun q => q.2 ^ 2 = q.1 ^ 3 + 7).card + 1

/-- p is a term of A399358. -/
def IsTerm (p : ℕ) : Prop :=
  ∃ h : p.Prime, 3 < p ∧ p ≠ 7 ∧ (@pointCount p ⟨h.ne_zero⟩).Prime

theorem main :
    {p | IsTerm p}.Infinite ∧
    ∃ C : ℝ, 505 / 1000 ≤ C ∧ C < 506 / 1000 ∧
      (fun x : ℕ => ({p | IsTerm p ∧ p ≤ x}.ncard : ℝ)) ~[atTop]
        (fun x : ℕ => C * x / Real.log x ^ 2) := by
  sorry

end OMA.S_oeis_a399358
