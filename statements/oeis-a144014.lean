import Mathlib

/-!
# A144014: E.g.f. satisfies: A'(x) = 1 + x*A(x)^4 where A(0) = 1.

Source: https://oeis.org/A144014 (Paul D. Hanna, 2008; asymptotic by Vaclav Kotesovec,
Feb 24 2014; OEIS Foundation, CC BY-SA 4.0).
Credit: @Solfanbtc

Conjecture (OEIS): a(n) ~ n^(n-1/6) * sqrt(2*Pi) / (3^(1/3) * GAMMA(1/3) * exp(n) * r^(n+2/3)),
where r = 0.52731343741213... ("multiplicative constant is conjectured, holds 14 decimal
places").

Formalization notes.
* The e.g.f. is the formal power series A over ℚ with A(0) = 1 and A' = 1 + X A^4 (this
  determines all coefficients recursively), and a(n) = n! [x^n] A. The statement quantifies over
  every such A; one exists, and it is unique.
* r is the constant of the entry, given only by its decimal expansion 0.52731343741213... (the
  radius of convergence of the e.g.f.). An asymptotic equivalence of this form determines r
  uniquely (two different values would change the ratio by a factor (r'/r)^n), so we state:
  there is r in [0.52731343741213, 0.52731343741214) for which the asymptotic holds.
* Real powers are `Real.rpow`, Γ is `Real.Gamma`, and "~" is `Asymptotics.IsEquivalent`.
-/

namespace OMA.S_oeis_a144014

open Asymptotics Filter

theorem main : ∀ A : PowerSeries ℚ, PowerSeries.constantCoeff A = 1 →
    PowerSeries.derivative ℚ A = 1 + PowerSeries.X * A ^ 4 →
    ∃ r : ℝ, (52731343741213 : ℝ) / 10 ^ 14 ≤ r ∧ r < (52731343741214 : ℝ) / 10 ^ 14 ∧
      (fun n : ℕ => (n.factorial : ℝ) * ((PowerSeries.coeff n A : ℚ) : ℝ)) ~[atTop]
        (fun n : ℕ => (n : ℝ) ^ ((n : ℝ) - 1 / 6) * Real.sqrt (2 * Real.pi) /
          ((3 : ℝ) ^ ((1 : ℝ) / 3) * Real.Gamma (1 / 3) * Real.exp n *
            r ^ ((n : ℝ) + 2 / 3))) := by
  sorry

end OMA.S_oeis_a144014
