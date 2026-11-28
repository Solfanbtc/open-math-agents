import Mathlib

/-!
# A235112: a(n) = the largest of the M-indices of the trees with n vertices.

Source: https://oeis.org/A235112
Credit: @Solfanbtc

Matula numbers: the one-vertex rooted tree has Matula number 1, and a rooted tree whose root has
children subtrees with Matula numbers `k_1, ..., k_r` has Matula number `prime(k_1)···prime(k_r)`
(`prime(k)` the k-th prime). This is a bijection between rooted trees and positive integers, so we
work with Matula numbers directly:
* the number of vertices is `V(1) = 1`, `V(m) = 1 + Σ V(k)` over the prime factors
  `prime(k)` of `m` counted with multiplicity (computed with fuel `m`, which suffices because
  each recursive call is on an index `k < prime(k) ≤ m`);
* rerooting at a child: if `prime(k) ∣ m` and `r = m / prime(k)`, the same tree rooted at the
  child whose subtree has number `k` has Matula number `k · prime(r)` (its children are the old
  children of that vertex, product `k`, plus the old root, whose remaining subtree has number `r`).
  The rooted trees isomorphic (as trees) to the tree of `m` are exactly the Matula numbers reachable
  from `m` by repeated rerooting.
The M-index of a tree (Deutsch) is the least Matula number among its rootings, and
`a(n) = A235112(n)` is the largest M-index among trees with `n` vertices.
Python3 confirms this model gives 1, 2, 3, 7, 16, 32, 64, 152, 361, 1273 for `n = 1..10`.

A235120(j) = `b((j+1)/2)^2` for odd `j` and `b(j/2) · b(j/2 + 1)` for even `j`, where
`b = A057452`: `b(1) = 8`, `b(k) = prime(b(k-1))`.

Conjecture (E. Deutsch, OEIS A235112): `a(n) = A235120(n - 6)` for `n ≥ 7`.
-/

namespace OMA.S_oeis_a235112

/-- `prime k`: the k-th prime, `prime 1 = 2`. -/
noncomputable def prime (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The index `k` of a prime `q = prime k`. -/
def primeIndex (q : ℕ) : ℕ := Nat.count Nat.Prime q + 1

/-- Vertex count of the rooted tree with Matula number `m`, with recursion fuel. -/
def verticesAux : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f + 1, m => if m ≤ 1 then 1 else
      1 + (m.primeFactorsList.map fun q => verticesAux f (primeIndex q)).sum

/-- The number of vertices of the rooted tree with Matula number `m ≥ 1`. -/
def vertices (m : ℕ) : ℕ := verticesAux m m

/-- One rerooting move on Matula numbers. -/
def Reroot (m m' : ℕ) : Prop :=
  ∃ q ∈ m.primeFactors, m' = primeIndex q * prime (m / q)

/-- The M-index of the tree underlying the rooted tree with Matula number `m`. -/
noncomputable def mIndex (m : ℕ) : ℕ := sInf {m' | Relation.ReflTransGen Reroot m m'}

/-- A235112(n): the largest M-index of a tree with `n` vertices. -/
noncomputable def a (n : ℕ) : ℕ := sSup {i | ∃ m, 1 ≤ m ∧ vertices m = n ∧ mIndex m = i}

/-- `bAux k = A057452(k + 1)`: 8, 19, 67, 331, ... -/
noncomputable def bAux : ℕ → ℕ
  | 0 => 8
  | k + 1 => prime (bAux k)

/-- A057452(k), `k ≥ 1`. -/
noncomputable def b (k : ℕ) : ℕ := bAux (k - 1)

/-- A235120(j), `j ≥ 1`. -/
noncomputable def A235120 (j : ℕ) : ℕ :=
  if Odd j then b ((j + 1) / 2) ^ 2 else b (j / 2) * b (j / 2 + 1)

/-- Deutsch's conjecture: `A235112(n) = A235120(n - 6)` for `n ≥ 7`. -/
theorem main : ∀ n : ℕ, 7 ≤ n → a n = A235120 (n - 6) := by
  sorry

end OMA.S_oeis_a235112
