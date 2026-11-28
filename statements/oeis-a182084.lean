import Mathlib

/-!
# A182084: a(n) = 3*n - n/p, where p is the smallest prime dividing n.

Source: https://oeis.org/A182084
Credit: @Solfanbtc

`a(n) = 3n - n/p` (offset 2), `p` the smallest prime factor of `n`: 5, 8, 10, 14, 15, 20, ...

Conjecture (OEIS A182084, citing J. Sheehan, Keszthely 1973): `a(n)` is the minimal number of
vertices of a non-bipartite `n`-regular graph of diameter 2 and girth 4.

Range: for `n = 2` the literal statement fails — the only non-bipartite 2-regular graph of diameter
2 is the 5-cycle, of girth 5, so no graph qualifies while `a(2) = 5` (the value 5 corresponds to
"triangle-free", girth `≥ 4`). For `n ≥ 3` a triangle-free graph of diameter 2 and girth `≥ 5` is a
Moore graph with `n^2 + 1 > 3n` vertices, so "girth 4" and "girth ≥ 4" give the same minimum. We
state the literal claim for `n ≥ 3`: `3n - n/p` is the least order of a non-bipartite `n`-regular
graph of diameter 2 and girth 4.
-/

namespace OMA.S_oeis_a182084

open scoped Classical in
/-- Orders of non-bipartite `n`-regular graphs of diameter 2 and girth 4. -/
def orders (n : ℕ) : Set ℕ :=
  {N | ∃ G : SimpleGraph (Fin N), G.IsRegularOfDegree n ∧ ¬ G.IsBipartite ∧ G.diam = 2 ∧
    G.girth = 4}

/-- The conjecture, for `n ≥ 3`. -/
theorem main : ∀ n : ℕ, 3 ≤ n → IsLeast (orders n) (3 * n - n / n.minFac) := by
  sorry

end OMA.S_oeis_a182084
