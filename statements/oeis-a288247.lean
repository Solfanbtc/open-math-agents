import Mathlib

/-!
# A288247: 2 * smallest possible area of a simple n-sided lattice polygon whose vertex coordinates x and y are both independent permutations of the integers 1 ... n, subject to the condition that none of its edges are mutually parallel.

Source: https://oeis.org/A288247 (Hugo Pfoertner, 2017; OEIS Foundation, CC BY-SA 4.0).
Background: Al Zimmermann's Programming Contest "Polygonal Areas".
Credit: @Solfanbtc

Conjecture (OEIS): a(n) = n-2 for all n > 15, i.e. the bound of Pick's theorem is achievable
for all larger n.

Formalization notes.
* A polygon is given by its vertices v(0), ..., v(n-1) in cyclic order, v(i) = (σ(i)+1, τ(i)+1)
  for two permutations σ, τ of Fin n (so the x-coordinates and the y-coordinates are each a
  permutation of 1, ..., n). Edge i joins v(i) and v(i+1 mod n).
* No two edges are parallel: the direction vectors of distinct edges have nonzero cross
  product. (In particular no three consecutive vertices are collinear, so the polygon really
  has n sides.)
* Simple: non-adjacent edges (as closed segments in ℝ^2) are disjoint. Adjacent edges share a
  vertex and, being non-parallel, meet only there.
* Twice the area is |Σ_i (x_i y_{i+1} - x_{i+1} y_i)| (shoelace formula), and a(n) is the least
  value over all admissible polygons. If there were none, `sInf` would give 0 ≠ n - 2, so the
  statement also asserts that admissible polygons exist.
* A python brute force of these definitions gives 3, 2, 3, 8, 9 for n = 3..7, the listed terms.
-/

namespace OMA.S_oeis_a288247

/-- Vertex i of the polygon given by the coordinate permutations σ, τ. -/
def vertex {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (i : Fin n) : ℤ × ℤ :=
  ((σ i : ℕ) + 1, (τ i : ℕ) + 1)

/-- The vertex after vertex i (cyclically). -/
def nextIdx {n : ℕ} (i : Fin n) : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

/-- Direction vector of edge i. -/
def edgeDir {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (i : Fin n) : ℤ × ℤ :=
  vertex σ τ (nextIdx i) - vertex σ τ i

/-- No two distinct edges are parallel. -/
def NoParallelEdges {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, i ≠ j →
    (edgeDir σ τ i).1 * (edgeDir σ τ j).2 - (edgeDir σ τ i).2 * (edgeDir σ τ j).1 ≠ 0

/-- The closed segment of edge i in ℝ^2. -/
def edgeSegment {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (i : Fin n) : Set (ℝ × ℝ) :=
  segment ℝ (((vertex σ τ i).1 : ℝ), ((vertex σ τ i).2 : ℝ))
    (((vertex σ τ (nextIdx i)).1 : ℝ), ((vertex σ τ (nextIdx i)).2 : ℝ))

/-- Simple: non-adjacent edges are disjoint. -/
def IsSimple {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, i ≠ j → nextIdx i ≠ j → nextIdx j ≠ i →
    Disjoint (edgeSegment σ τ i) (edgeSegment σ τ j)

/-- Twice the area (shoelace formula). -/
def twiceArea {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : ℕ :=
  (∑ i : Fin n, ((vertex σ τ i).1 * (vertex σ τ (nextIdx i)).2 -
    (vertex σ τ (nextIdx i)).1 * (vertex σ τ i).2)).natAbs

/-- A288247(n). -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {A | ∃ σ τ : Equiv.Perm (Fin n), NoParallelEdges σ τ ∧ IsSimple σ τ ∧ twiceArea σ τ = A}

theorem main : ∀ n : ℕ, 15 < n → a n = n - 2 := by
  sorry

end OMA.S_oeis_a288247
