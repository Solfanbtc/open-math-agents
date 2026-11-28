import Mathlib

/-!
# A179525: G.f.: A(x) = Sum{n>=0} Product{k=1..n} ((1+x)^k - 1).

Source: https://oeis.org/A179525
Credit: @Solfanbtc

Claim (entry formula, Vít Jelínek, 2012): a(n) ~ c·n!·(12/π²)^n as n → ∞, where
c = 6·√2·exp(-π²/24)/π². This was conjectured and is now proved: Hsien-Kuei Hwang and Emma Yu
Jin, "Asymptotics and statistics on Fishburn matrices and their generalizations",
arXiv:1911.06690 (2019), Table 3, p. 26, as noted in the entry by Peter Bala (2021).

(The desk excerpt also quotes Gladkovskii's conjectural infinite continued fraction
Q(0) for the g.f.; it is a separate claim, about an infinite continued fraction whose meaning as a
limit of truncations the entry leaves unspecified, and is not part of this statement.)

Definition. The product Π_{k=1..m}((1+x)^k - 1) is divisible by x^m, so the coefficient of x^n in
A(x) is the coefficient of x^n in the finite sum over m ≤ n; this is computed with integer
polynomials. A python computation of this truncated sum reproduces all 12 listed terms
1, 1, 2, 7, 33, 197, 1419, 11966, 115575, 1257718, 15223822, 202860828.
-/

namespace OMA.S_oeis_a179525

open Polynomial

/-- A179525(n) = [x^n] Σ_{m=0..n} Π_{k=1..m} ((1+x)^k - 1). -/
noncomputable def a (n : ℕ) : ℤ :=
  (∑ m ∈ Finset.range (n + 1), ∏ k ∈ Finset.Icc 1 m, ((X + 1 : ℤ[X]) ^ k - 1)).coeff n

/-- c = 6·√2·exp(-π²/24)/π². -/
noncomputable def c : ℝ := 6 * Real.sqrt 2 * Real.exp (-Real.pi ^ 2 / 24) / Real.pi ^ 2

theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (c * n.factorial * (12 / Real.pi ^ 2) ^ n))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a179525
