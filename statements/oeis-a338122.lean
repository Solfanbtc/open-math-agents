import Mathlib

/-!
# A338122: Place three points evenly spaced around a circle, draw n evenly spaced rays from each of the points, a(n) is the number of regions thus created.

Source: https://oeis.org/A338122 (OEIS Foundation, CC BY-SA 4.0; conjectures by Lars Blomberg,
Oct 25 2020).
Credit: @Solfanbtc

Definition (OEIS): place three points evenly spaced around a circle, draw n evenly spaced rays
from each of the points; a(n) is the number of regions thus created. The first ray from each
point goes opposite to the direction to the center of the circle. Should a ray hit another point
it is terminated there.

Conjectures (OEIS, Lars Blomberg):
* a(n) = (3n^2 + b n + c)/4, with (b, c) read from the table of the entry according to the
  residue of n (blank entries are 0): n ≡ 1 (mod 12): (11, -10); n ≡ 2, 10 (mod 12): (6, 0);
  n ≡ 3: (5, -2); n ≡ 5: (11, -6); n ≡ 6: (-2, 24); n ≡ 7: (11, 8); n ≡ 9: (5, 4);
  n ≡ 11: (11, -12); n ≡ 4, 20 (mod 24): (0, 24); n ≡ 8, 16 (mod 24): (0, 48);
  n ≡ 0 (mod 120): (-26, 0); n ≡ 12, 36, 84, 108 (mod 120): (-26, 168);
  n ≡ 24, 48, 72, 96 (mod 120): (-26, 192); n ≡ 60 (mod 120): (-26, -24).
  ("Conjectured for 1 <= n <= 800": checked there, conjectured for all n ≥ 1.)
* a(n) = 2160-a(n-4)+a(n-12)+a(n-16)+a(n-60)+a(n-64)-a(n-72)-a(n-76), n>78.

Formalization notes.
* The circle is the unit circle centered at the origin of ℝ^2 and the points are
  p_k = (cos(2πk/3), sin(2πk/3)), k = 0, 1, 2. The rays from p_k have directions
  2πk/3 + 2πj/n, j = 0, ..., n-1 (j = 0 points away from the center). A ray that contains
  another point p_m is cut at p_m (kept as the segment from p_k to p_m).
* Regions are the connected components of the complement in ℝ^2 of the union of the rays and
  segments. (The entry's illustrations clip the picture by a circle larger than all
  intersection points; this cuts each unbounded region into one bounded piece and leaves the
  count unchanged.) For n = 1 the three outward rays leave the plane connected: a(1) = 1.
* The closed form is stated multiplied by 4 in ℤ, for n ≥ 1; the recurrence in ℤ for n > 78.
* Python: the table reproduces the 20 listed terms (and 4 divides 3n^2 + bn + c in every case),
  and the closed form satisfies the recurrence for 79 ≤ n < 3000.
-/

namespace OMA.S_oeis_a338122

open Real

/-- The three points. -/
noncomputable def pt (k : Fin 3) : ℝ × ℝ := (cos (2 * π * k / 3), sin (2 * π * k / 3))

/-- The ray from `P` in direction `α`. -/
def ray (P : ℝ × ℝ) (α : ℝ) : Set (ℝ × ℝ) := {x | ∃ t : ℝ, 0 ≤ t ∧ x = P + t • (cos α, sin α)}

/-- Ray j of point k, cut at any other point lying on it. -/
noncomputable def cutRay (n : ℕ) (k : Fin 3) (j : ℕ) : Set (ℝ × ℝ) :=
  let R := ray (pt k) (2 * π * k / 3 + 2 * π * j / n)
  {x | x ∈ R ∧ ∀ m : Fin 3, m ≠ k → pt m ∈ R → x ∈ segment ℝ (pt k) (pt m)}

/-- The union of all rays (and cut rays). -/
noncomputable def drawing (n : ℕ) : Set (ℝ × ℝ) := ⋃ (k : Fin 3) (j ∈ Finset.range n), cutRay n k j

/-- A338122(n): the number of regions. -/
noncomputable def a (n : ℕ) : ℕ := Nat.card (ConnectedComponents ↥(drawing n)ᶜ)

/-- The coefficients (b, c) of Blomberg's table for n. -/
def coeffs (n : ℕ) : ℤ × ℤ :=
  if n % 12 = 1 then (11, -10)
  else if n % 12 = 2 ∨ n % 12 = 10 then (6, 0)
  else if n % 12 = 3 then (5, -2)
  else if n % 12 = 5 then (11, -6)
  else if n % 12 = 6 then (-2, 24)
  else if n % 12 = 7 then (11, 8)
  else if n % 12 = 9 then (5, 4)
  else if n % 12 = 11 then (11, -12)
  else if n % 24 = 4 ∨ n % 24 = 20 then (0, 24)
  else if n % 24 = 8 ∨ n % 24 = 16 then (0, 48)
  else if n % 120 = 0 then (-26, 0)
  else if n % 120 = 12 ∨ n % 120 = 36 ∨ n % 120 = 84 ∨ n % 120 = 108 then (-26, 168)
  else if n % 120 = 24 ∨ n % 120 = 48 ∨ n % 120 = 72 ∨ n % 120 = 96 then (-26, 192)
  else (-26, -24)

theorem main :
    (∀ n : ℕ, 1 ≤ n → 4 * (a n : ℤ) = 3 * n ^ 2 + (coeffs n).1 * n + (coeffs n).2) ∧
    (∀ n : ℕ, 78 < n → (a n : ℤ) = 2160 - a (n - 4) + a (n - 12) + a (n - 16) + a (n - 60) +
      a (n - 64) - a (n - 72) - a (n - 76)) := by
  sorry

end OMA.S_oeis_a338122
