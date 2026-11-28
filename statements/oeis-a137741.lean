import Mathlib

/-!
# A137741: Number of different strings of length n+4 obtained from "123...n" by iteratively duplicating any substring.

Source: https://oeis.org/A137741
Credit: @Solfanbtc

Starting from the string `1 2 ... n`, one step replaces a factorization `u v w` with `v` nonempty by
`u v v w` (duplication of the substring `v`). `a(n)` (offset 1) is the number of distinct strings
of length `n + 4` reachable by finitely many steps. Strings are lists of naturals. A BFS in
Python reproduces `a(1..7) = 1, 16, 54, 119, 218, 360, 555`.

Conjecture (M. F. Hasler, OEIS %F): `a(n) = (n+3)(n³ + 15n² + 50n - 96)/24` for `n > 2`. C. Barker's
conjectured g.f. is equivalent. The numerator is always divisible by 24 here, since it is
`24 a(n)`. The formula agrees with the BFS for `3 ≤ n ≤ 7`.
-/

namespace OMA.S_oeis_a137741

/-- Strings reachable from `1 2 ... n` by iterated substring duplication. -/
inductive Reach (n : ℕ) : List ℕ → Prop
  | base : Reach n ((List.range n).map (· + 1))
  | dup (u v w : List ℕ) : v ≠ [] → Reach n (u ++ v ++ w) → Reach n (u ++ v ++ v ++ w)

theorem main : ∀ n : ℕ, 3 ≤ n →
    {s : List ℕ | Reach n s ∧ s.length = n + 4}.ncard =
      (n + 3) * (n ^ 3 + 15 * n ^ 2 + 50 * n - 96) / 24 := by
  sorry

end OMA.S_oeis_a137741
