import Mathlib

/-!
# A400778: Array read by antidiagonals: T(n,k) is the number of ways to place mirrors between neighboring dots of an n X k grid of dots so th

Source: https://oeis.org/A400778
Credit: @Solfanbtc

Mirror curves (Gerdes). The `n × k` dots sit at the centres of the unit squares of an `n × k`
rectangle; each of the `n(k-1) + k(n-1)` sides shared by two squares carries a two-sided mirror or
not. A ray starts at the midpoint of a side, moves at 45°, reflects off the border and off every
mirror, and passes straight through sides without a mirror. `T(n, k)` counts the mirror placements
for which the resulting mirror curve is a single closed path.

Model in doubled coordinates. The rectangle is `[0, 2k] × [0, 2n]`; side midpoints are the
lattice points `(X, Y)` in it with `X + Y` odd (vertical sides: `X` even; horizontal: `Y` even);
internal sides are those not on the border. A state `(X, Y, dx, dy)` is a midpoint and a diagonal
direction `dx, dy ∈ {1, -1}` pointing into the rectangle. One move goes to `Q = (X + dx, Y + dy)`;
if the side at `Q` is on the border or carries a mirror, the direction component normal to it is
reversed (`dx` for a vertical side, `dy` for a horizontal one). The orbits of this map are the
closed paths of the curve, each traversed in both orientations, so the curve is a single closed
path iff there are exactly 2 orbits. A python3 count with this model gives the listed values for
`n, k ≤ 3` and for `(n, k) = (2, 4), (2, 5), (3, 4), (1, 5)`; `#eval` of a computable mirror of these
Lean definitions gives `T(1,3) = 1`, `T(2,2) = 4`, `T(2,3) = T(3,2) = 16`, and `gcd(n, k)` paths
(`2 gcd(n, k)` orbits) without mirrors, as stated in the entry.

Conjectures (K. Sharma, OEIS A400778), stated together (all checked there for `k ≤ 22`; the last
for `n + k ≤ 17`):
`T(2,k) = 4^(k-1)`; `T(3,k) = 4^(k-1) · A001353(k)` (A001353: 0, 1, 4, 15, 56, ...,
`b(k+2) = 4 b(k+1) - b(k)`); `T(4,k) = 64 T(4,k-1) - 512 T(4,k-2)` for `k ≥ 4`;
`T(5,k) = 256 T(5,k-1) - 11776 T(5,k-2) + 65536 T(5,k-3) - 65536 T(5,k-4)` for `k ≥ 6`;
`T(6,k) = 1024 T(6,k-1) - 237568 T(6,k-2) + 12582912 T(6,k-3) - 150994944 T(6,k-4)` for `k ≥ 6`;
`T(n,k) ≤ 4^((n-1)(k-1))`, with equality exactly when `n ≤ 2` or `k ≤ 2` (`n, k ≥ 1`).
-/

namespace OMA.S_oeis_a400778

/-- The lattice points of `[0, 2k] × [0, 2n]`. -/
def box (n k : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.range (2 * k + 1)) ×ˢ (Finset.range (2 * n + 1))).image fun p => ((p.1 : ℤ), (p.2 : ℤ))

/-- Midpoints of the internal sides. -/
def internalSides (n k : ℕ) : Finset (ℤ × ℤ) :=
  (box n k).filter fun p => Odd (p.1 + p.2) ∧ 0 < p.1 ∧ p.1 < 2 * k ∧ 0 < p.2 ∧ p.2 < 2 * n

/-- Valid states: a side midpoint and a diagonal direction pointing into the rectangle. -/
def states (n k : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  ((box n k) ×ˢ (({1, -1} : Finset ℤ) ×ˢ ({1, -1} : Finset ℤ))).image
      (fun s => (s.1.1, s.1.2, s.2.1, s.2.2)) |>.filter fun s =>
    Odd (s.1 + s.2.1) ∧ 0 ≤ s.1 + s.2.2.1 ∧ s.1 + s.2.2.1 ≤ 2 * k ∧
      0 ≤ s.2.1 + s.2.2.2 ∧ s.2.1 + s.2.2.2 ≤ 2 * n

/-- One move of the light ray, for the mirror set `M`. -/
def step (n k : ℕ) (M : Finset (ℤ × ℤ)) (s : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  let X := s.1 + s.2.2.1
  let Y := s.2.1 + s.2.2.2
  let refl := (X, Y) ∈ M ∨ X = 0 ∨ X = 2 * k ∨ Y = 0 ∨ Y = 2 * n
  if refl then
    (if Even X then (X, Y, -s.2.2.1, s.2.2.2) else (X, Y, s.2.2.1, -s.2.2.2))
  else (X, Y, s.2.2.1, s.2.2.2)

/-- The orbit of a state. -/
def orbit (n k : ℕ) (M : Finset (ℤ × ℤ)) (s : ℤ × ℤ × ℤ × ℤ) : Set (ℤ × ℤ × ℤ × ℤ) :=
  {t | ∃ j : ℕ, (step n k M)^[j] s = t}

/-- The mirror curve of `M` is a single closed path: exactly two (oriented) orbits. -/
def SingleLoop (n k : ℕ) (M : Finset (ℤ × ℤ)) : Prop :=
  {O | ∃ s ∈ states n k, O = orbit n k M s}.ncard = 2

/-- `T(n, k)`. -/
noncomputable def T (n k : ℕ) : ℕ :=
  {M : Finset (ℤ × ℤ) | M ⊆ internalSides n k ∧ SingleLoop n k M}.ncard

/-- A001353 (offset 0): 0, 1, 4, 15, 56, ... -/
def A001353 : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | k + 2 => 4 * A001353 (k + 1) - A001353 k

/-- Sharma's six conjectures on A400778. -/
theorem main :
    (∀ k : ℕ, 1 ≤ k → T 2 k = 4 ^ (k - 1)) ∧
    (∀ k : ℕ, 1 ≤ k → (T 3 k : ℤ) = 4 ^ (k - 1) * A001353 k) ∧
    (∀ k : ℕ, 4 ≤ k → (T 4 k : ℤ) = 64 * T 4 (k - 1) - 512 * T 4 (k - 2)) ∧
    (∀ k : ℕ, 6 ≤ k → (T 5 k : ℤ) = 256 * T 5 (k - 1) - 11776 * T 5 (k - 2) +
      65536 * T 5 (k - 3) - 65536 * T 5 (k - 4)) ∧
    (∀ k : ℕ, 6 ≤ k → (T 6 k : ℤ) = 1024 * T 6 (k - 1) - 237568 * T 6 (k - 2) +
      12582912 * T 6 (k - 3) - 150994944 * T 6 (k - 4)) ∧
    (∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      T n k ≤ 4 ^ ((n - 1) * (k - 1)) ∧ (T n k = 4 ^ ((n - 1) * (k - 1)) ↔ n ≤ 2 ∨ k ≤ 2)) := by
  sorry

end OMA.S_oeis_a400778
