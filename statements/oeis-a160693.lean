import Mathlib

/-!
# A160693: Numerator of the 2n-th raw moment for distribution of distances between two points picked at random in the interior of a unit cube

Source: https://oeis.org/A160693
Credit: @Solfanbtc

For two independent uniform random points `x, y` of the unit cube `[0,1]^3`, the `2n`-th raw
moment of their distance is `E |x - y|^(2n) = ∫∫_{[0,1]^3 × [0,1]^3} (Σ_i (x_i - y_i)^2)^n`
(the cube has volume 1). A160693 / A160694 are its numerators / denominators:
1, 1/2, 11/30, 211/630, 187/525, ...

Conjecture (J. Houdayer, Nov 23 2016, OEIS A160693):
`a(n)/A160694(n) = n! Σ_{i=0..n, j=0..n-i} 1/((i+1)! (j+1)! (n-i-j+1)! (2i+1)(2j+1)(2(n-i-j)+1))`.
We state it as an equality between the moment (a real number) and this rational number.
(It follows from the multinomial expansion of `(Σ_i (x_i-y_i)^2)^n` and
`E (x - y)^(2k) = 1/((k+1)(2k+1))` for one coordinate; it is stated as in the entry.)
`#eval` of `houdayer` gives 1, 1/2, 11/30, 211/630, 187/525, 5899/13860, 3524083/6306300,
28603/36036, the first 8 listed fractions.
-/

namespace OMA.S_oeis_a160693

open MeasureTheory

/-- The unit cube `[0,1]^3`. -/
def cube : Set (Fin 3 → ℝ) := Set.pi Set.univ fun _ => Set.Icc 0 1

/-- The `2n`-th raw moment of the distance between two random points of the unit cube. -/
noncomputable def moment (n : ℕ) : ℝ :=
  ∫ p in cube ×ˢ cube, (∑ i, (p.1 i - p.2 i) ^ 2) ^ n

/-- Houdayer's closed form. -/
def houdayer (n : ℕ) : ℚ :=
  n.factorial * ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1),
    1 / (((i + 1).factorial * (j + 1).factorial * (n - i - j + 1).factorial : ℕ) *
      ((2 * i + 1) * (2 * j + 1) * (2 * (n - i - j) + 1) : ℕ) : ℚ)

/-- Houdayer's conjecture: the moment equals the closed form, for every `n ≥ 0`. -/
theorem main : ∀ n : ℕ, moment n = (houdayer n : ℝ) := by
  sorry

end OMA.S_oeis_a160693
