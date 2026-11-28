import Mathlib

/-!
# A389646: Maximum number of edges that need to be removed from a triangle-free graph on n vertices to make it bipartite.

Source: https://oeis.org/A389646
Credit: @Solfanbtc

`a(n)` (offset 1) is the maximum, over triangle-free graphs `G` on `n` vertices, of the least
number of edges whose removal makes `G` bipartite. Data: 0, 0, 0, 0, 1, 1, 1, 2, 2, 4, 4, 5, 6,
7, 9, 9, 10, 12, 13, 16, 16, 17, 20 (n = 1..23).

Conjecture (Erdős, as recorded in OEIS A389646): `n^2/25` edges always suffice, i.e.
`a(n) ≤ n^2/25` for every `n`: every triangle-free graph on `n` vertices can be made bipartite by
deleting at most `n^2/25` edges. We state it as `25 · (number of deleted edges) ≤ n^2`.
All 23 listed values satisfy it (e.g. `a(23) = 20 ≤ 529/25`); it is sharp for `5 ∣ n` by the
balanced blow-up of `C_5`.

Relation to upstream: `FormalConjectures/ErdosProblems/23.lean` (`erdos_23`) states the case of
`5m` vertices (at most `m^2` edges). The statement here, for every number of vertices, implies
it but is not implied by it (adding isolated vertices only gives `⌈n/5⌉^2`).
-/

namespace OMA.S_oeis_a389646

open scoped Classical in
/-- Erdős's conjecture: every triangle-free graph on `n` vertices becomes bipartite after
deleting at most `n^2/25` edges. -/
theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      25 * (G.edgeFinset \ H.edgeFinset).card ≤ Fintype.card V ^ 2 := by
  sorry

end OMA.S_oeis_a389646
