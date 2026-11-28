import Mathlib

/-!
# A160089: The maximum of the absolute value of the coefficients of Pn = (1-x)(1-x^2)(1-x^3)...(1-x^n).

Source: https://oeis.org/A160089 (OEIS Foundation, CC BY-SA 4.0; conjecture by Vaclav Kotesovec,
May 04 2018). Related: A133871(n) = Integral_{0..1} Product_{j=1..n} 4*sin^2(Pi*j*x) dx.
Credit: @Solfanbtc

Conjecture (OEIS): a(n)^(1/n) ~ sqrt(A133871(n)^(1/n)) ~ 1.21971547612163368901359933...

Formalization notes.
* a(n) is the largest absolute value of a coefficient of P_n = Π_{k=1..n} (1 - x^k) ∈ ℤ[x]
  (degree n(n+1)/2); a(0) = 1.
* A133871(n) is its defining integral (a positive real number).
* The conjecture is the asymptotic equivalence a(n)^(1/n) ~ (A133871(n)^(1/n))^(1/2) as n → ∞,
  stated with `Asymptotics.IsEquivalent` and real powers. The numerical value 1.2197... is the
  square root of the growth constant d = 1.4877... of A133871 (Ward 2013, as cited in A133871);
  it is a consequence and is not stated separately.
* Lean #eval of a list-based computation of the coefficients of P_n gives maxima 1, 1, 1, 1,
  2, 1, 2, 2, 2, 2, 3, 2, 4 for n = 0..12, as in the data.
-/

namespace OMA.S_oeis_a160089

open Asymptotics Filter Polynomial

/-- P_n = (1 - x)(1 - x^2)...(1 - x^n). -/
noncomputable def P (n : ℕ) : ℤ[X] := ∏ k ∈ Finset.Icc 1 n, (1 - X ^ k)

/-- A160089(n): the largest absolute value of a coefficient of P_n. -/
noncomputable def a (n : ℕ) : ℕ :=
  (Finset.range (n * (n + 1) / 2 + 1)).sup fun i => ((P n).coeff i).natAbs

/-- A133871(n) = ∫_0^1 Π_{j=1..n} 4 sin^2(π j x) dx. -/
noncomputable def A133871 (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∏ j ∈ Finset.Icc 1 n, 4 * Real.sin (Real.pi * j * x) ^ 2

theorem main :
    (fun n : ℕ => (a n : ℝ) ^ (1 / (n : ℝ))) ~[atTop]
      (fun n : ℕ => (A133871 n ^ (1 / (n : ℝ))) ^ (1 / (2 : ℝ))) := by
  sorry

end OMA.S_oeis_a160089
