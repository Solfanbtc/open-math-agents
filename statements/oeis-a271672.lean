import Mathlib

/-!
# A271672: Number of n-step excursions on the 9-dimensional f.c.c. lattice.

Source: https://oeis.org/A271672
Credit: @Solfanbtc

`a(n)` is the number of walks in `ℤ^9` of `n` steps starting and ending at the origin, each step
having exactly two nonzero entries, each `±1` (there are `4·C(9,2) = 144` steps).
Data: 1, 0, 144, 4032, 219024, 12942720, ...

Conjectures (C. Koutschan; Hassani–Koutschan–Maillard–Zenine, arXiv:1601.05657), stated together:
* `a(n)` satisfies a linear recurrence of order 22 with polynomial coefficients of degree 151:
  there are `c_0, ..., c_22 ∈ ℚ[n]` of degree `≤ 151`, with `c_22 ≠ 0`, such that
  `Σ_{i=0}^{22} c_i(n) a(n+i) = 0` for all `n ≥ 0`;
* the probability generating function `P(z) = Σ a(n) (z/144)^n` satisfies a linear ODE of order
  18 with polynomial coefficients of degree 169: there are `q_0, ..., q_18 ∈ ℚ[z]` of degree
  `≤ 169`, `q_18 ≠ 0`, with `Σ_{i=0}^{18} q_i(z) P^{(i)}(z) = 0` (as formal power series).
The explicit operators are in Koutschan's data files (fcc9_rec.txt, fcc9_mop.txt), which were not
reachable here; we state the existence of operators of the announced order and degree.
(That `a(n)` satisfies *some* recurrence with polynomial coefficients is a known consequence of
D-finiteness of diagonals; the content is the order/degree bound.)
Checked with python3: 144 steps, and `a(0..4) = 1, 0, 144, 4032, 219024` as in the data.
-/

namespace OMA.S_oeis_a271672

open PowerSeries

/-- The 144 steps of the 9-dimensional f.c.c. lattice. -/
def steps : Finset (Fin 9 → ℤ) :=
  ((Finset.univ : Finset (Fin 9 → Fin 3)).image fun f i => ((f i : ℕ) : ℤ) - 1).filter
    fun v => ∑ i, v i ^ 2 = 2

/-- A271672(n): the number of closed `n`-step walks from the origin. -/
def a (n : ℕ) : ℕ := Fintype.card {w : Fin n → steps // ∑ i, (w i : Fin 9 → ℤ) = 0}

/-- `P(z) = Σ a(n) (z/144)^n`. -/
noncomputable def P : ℚ⟦X⟧ := PowerSeries.mk fun n => (a n : ℚ) / 144 ^ n

/-- Koutschan's recurrence (order 22, degree 151) and ODE (order 18, degree 169). -/
theorem main :
    (∃ c : Fin 23 → Polynomial ℚ, (∀ i, (c i).natDegree ≤ 151) ∧ c 22 ≠ 0 ∧
      ∀ n : ℕ, ∑ i : Fin 23, (c i).eval (n : ℚ) * (a (n + i) : ℚ) = 0) ∧
    (∃ q : Fin 19 → Polynomial ℚ, (∀ i, (q i).natDegree ≤ 169) ∧ q 18 ≠ 0 ∧
      ∑ i : Fin 19, ((q i : Polynomial ℚ) : ℚ⟦X⟧) * (⇑(PowerSeries.derivative ℚ))^[i] P = 0) := by
  sorry

end OMA.S_oeis_a271672
