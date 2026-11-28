import Mathlib

/-!
# A130145: Number of nonisomorphic orthogonal arrays OA(8*n+4,4,2,2).

Source: https://oeis.org/A130145
Credit: @Solfanbtc

An orthogonal array `OA(N, 4, 2, 2)` has `N` runs (rows), 4 factors (columns), 2 levels and
strength 2: in every pair of columns, each of the 4 level pairs occurs in exactly `N/4` rows. Row
order is irrelevant, so an array is a multiplicity function `c : {0,1}^4 → ℕ` with total `N`.
Two arrays are isomorphic when one is obtained from the other by permuting rows, permuting
columns, and permuting the levels within columns, i.e. `c'(x) = c(x ∘ σ + s)` for a permutation
`σ` of the columns and a vector of level swaps `s ∈ (ZMod 2)^4`. `a(n)` (offset 1) is the number
of isomorphism classes for `N = 8n + 4`, counted as the number of distinct orbits.

Conjecture (Sean A. Irvine, Jul 14 2022): A130145 is the sequence of partial sums of A115266,
i.e. `a(n) = Sum_{i=0..n-1} A115266(i)`. A115266 has g.f.
`(1+x+x^2)^2/((1-x^3)^4 (1-x^2)) = 1/((1-x)^2 (1-x^2) (1-x^3)^2)`, so `A115266(i)` counts the
`(t_0, ..., t_4) ∈ ℕ^5` with `t_0 + t_1 + 2t_2 + 3t_3 + 3t_4 = i` (partitions of `i` into parts
1, 2, 3 with two sorts of 1 and of 3, as in its entry). This agrees with C. Barker's empirical
g.f. `x/((x-1)^6 (x+1) (x^2+x+1)^2)` for A130145. A python enumeration of the orbits gives
`a(1) = 1`, `a(2) = 3`.
-/

namespace OMA.S_oeis_a130145

/-- `c` is an `OA(N, 4, 2, 2)`, given by the multiplicity of each run in `{0,1}^4`. -/
def IsOA (N : ℕ) (c : (Fin 4 → ZMod 2) → ℕ) : Prop :=
  ∑ x, c x = N ∧ ∀ i j : Fin 4, i ≠ j → ∀ u v : ZMod 2,
    ∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod 2 => x i = u ∧ x j = v), c x = N / 4

/-- `c'` is obtained from `c` by a column permutation `σ` and level swaps `s`. -/
def Iso (c c' : (Fin 4 → ZMod 2) → ℕ) : Prop :=
  ∃ σ : Equiv.Perm (Fin 4), ∃ s : Fin 4 → ZMod 2, ∀ x, c' x = c (fun i => x (σ i) + s i)

/-- `a(n)`: the number of isomorphism classes of `OA(8n+4, 4, 2, 2)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  {S : Set ((Fin 4 → ZMod 2) → ℕ) | ∃ c, IsOA (8 * n + 4) c ∧ S = {c' | Iso c c'}}.ncard

/-- A115266(i): the number of `t ∈ ℕ^5` with `t_0 + t_1 + 2t_2 + 3t_3 + 3t_4 = i`. -/
def b (i : ℕ) : ℕ :=
  (Finset.univ.filter fun t : Fin 5 → Fin (i + 1) =>
    ∑ k, ![1, 1, 2, 3, 3] k * (t k : ℕ) = i).card

/-- Irvine's conjecture: A130145 is the sequence of partial sums of A115266. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n = ∑ i ∈ Finset.range n, b i := by
  sorry

end OMA.S_oeis_a130145
