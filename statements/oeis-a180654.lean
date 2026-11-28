import Mathlib

/-!
# A180654: E.g.f.: A(x) = Sum{n>=0} log( Sum{k=0..n} C(n,k)^2*x^k )^n*x^n/(n!*n^n).

Source: https://oeis.org/A180654
Credit: @Solfanbtc

Reading of the definition. The name (and the comment formulas) contain a factor `x^n`, but the
entry's example `A(x) = 1 + log(1+x) + log(1+4x+x^2)^2/(2!·2^2) + log(1+9x+9x^2+x^3)^3/(3!·3^3) + ...`,
its PARI program (`log(...)^m/m^m/m!`), its data, and the comparison identity
`1 + x = Σ_n log((1+x)^n)^n/(n!·n^n)` all use the series **without** `x^n`. We follow them:
`F_e(x) = Σ_{n ≥ 0} log(P_n(x))^n / (n! n^n)` with `P_n(x) = Σ_{k=0..n} C(n,k)^(e(n)) x^k`
(the `n = 0` term is 1). Since `log(P_n)` has zero constant term, only `n ≤ m` contribute to
`[x^m]`, so the series is defined coefficientwise. A180654 is `m! [x^m] F_e` for `e(n) = 2`:
1, 1, 3, -13, -321, 13434, ... (python3 with this reading reproduces all 15 listed terms; with the
extra `x^n` it does not).

Conjectures (P. D. Hanna, OEIS A180654), stated together:
2. for every integer `p ≥ 1`, all `m! [x^m] F_p(x)` (`e(n) = p`) are integers;
3. all `m! [x^m] G(x)` are integers, where `G = F_e` with `e(n) = n`.
(Conjecture 1, integrality of A180654 itself, is the case `p = 2` of conjecture 2.)
Python3 confirms these for `m ≤ 15` (with `p = 1, 2, 3, 4`).
-/

namespace OMA.S_oeis_a180654

open PowerSeries

/-- `P_n(x) = Σ_{k=0..n} C(n,k)^(e n) x^k`. -/
noncomputable def P (e : ℕ → ℕ) (n : ℕ) : ℚ⟦X⟧ :=
  ∑ k ∈ Finset.range (n + 1), ((Nat.choose n k ^ e n : ℕ) : ℚ⟦X⟧) * X ^ k

/-- `F_e(x) = Σ_n log(P_n(x))^n / (n! n^n)`, coefficientwise; `log(1 + Q)` is
`PowerSeries.subst Q (PowerSeries.log ℚ)`. -/
noncomputable def F (e : ℕ → ℕ) : ℚ⟦X⟧ :=
  mk fun m => ∑ n ∈ Finset.range (m + 1),
    coeff m ((PowerSeries.subst (P e n - 1) (PowerSeries.log ℚ)) ^ n) /
      ((n.factorial : ℚ) * (n : ℚ) ^ n)

/-- The e.g.f. coefficients `m! [x^m] f` are all integers. -/
def IntEGF (f : ℚ⟦X⟧) : Prop := ∀ m : ℕ, ∃ z : ℤ, (m.factorial : ℚ) * coeff m f = z

/-- Hanna's conjectures 2 and 3 (which include conjecture 1). -/
theorem main : (∀ p : ℕ, 1 ≤ p → IntEGF (F fun _ => p)) ∧ IntEGF (F fun n => n) := by
  sorry

end OMA.S_oeis_a180654
