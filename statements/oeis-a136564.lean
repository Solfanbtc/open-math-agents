import Mathlib

/-!
# A136564: Array read by rows: T(n,k) is the number of directed multigraphs with loops with n arcs, k vertices, and no vertex of degree 0.

Source: https://oeis.org/A136564
Credit: @Solfanbtc

A directed multigraph with loops on the vertex set `Fin k` with `n` arcs is a function `f`
giving the multiplicity `f i j` of the arc `i → j` (loops `i → i` allowed), with total
multiplicity `n`; multiplicities are at most `n`, so `f : Fin k → Fin k → Fin (n+1)`. No vertex
has degree 0 when every vertex lies on some arc. Graphs are counted up to isomorphism
(relabeling the vertices by a permutation). `T(n, k)` is the number of classes; row `n ≥ 1` has
`1 ≤ k ≤ 2n`: `1, 1; 1, 5, 4, 1; 1, 9, 21, 16, 4, 1; ...` (python3 brute force reproduces rows
1 to 3).

The entry gives `T(n, 2n-k) = A144047(k)` for `n` large enough, A144047 being these limiting
values, and conjectures that `n ≥ 2k` is enough. Since A144047(k) = `T(2k, 3k)`, the conjecture
says `T(n, 2n - k) = T(2k, 3k)` for all `n ≥ 2k` (for `k = 0` both sides are 1, the empty
graph being the only graph with no arcs and no vertices). The data agrees: `T(n, 2n-1) = 4` for
`n ≥ 2`, `T(n, 2n-2) = 22` for `n ≥ 4`, `T(n, 2n-3) = 111` for `n = 6, 7`.
-/

namespace OMA.S_oeis_a136564

/-- Directed multigraphs with loops on `Fin k` with `n` arcs and no isolated vertex. -/
def Graphs (n k : ℕ) : Type :=
  {f : Fin k → Fin k → Fin (n + 1) //
    ∑ i, ∑ j, ((f i j : ℕ)) = n ∧ ∀ v, ∃ u, (f v u : ℕ) ≠ 0 ∨ (f u v : ℕ) ≠ 0}

/-- Isomorphism of such graphs: a relabeling of the vertices. -/
def Iso {n k : ℕ} (f g : Graphs n k) : Prop :=
  ∃ σ : Equiv.Perm (Fin k), ∀ i j, g.1 (σ i) (σ j) = f.1 i j

/-- `T(n, k)`: the number of isomorphism classes. -/
noncomputable def T (n k : ℕ) : ℕ := Nat.card (Quot (@Iso n k))

/-- Conjecture: `T(n, 2n - k)` already takes its limiting value A144047(k) = `T(2k, 3k)` for
`n ≥ 2k`. -/
theorem main : ∀ k n : ℕ, 2 * k ≤ n → T n (2 * n - k) = T (2 * k) (3 * k) := by
  sorry

end OMA.S_oeis_a136564
