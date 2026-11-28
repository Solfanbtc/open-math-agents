import Mathlib

/-!
# A121716: Fixed points of the permutations A121711, A121713, A121714 and A121715.

Source: https://oeis.org/A121716
Credit: @Solfanbtc

A121711: `b(1) = 1`, and `b(k)` is the least positive integer not used before with
`gcd(s + 1, b(k)) > gcd(s, b(k) + 1)`, where `s = b(1) + ... + b(k-1)` (A121712). It is the
lexicographically earliest permutation with this property: 1, 2, 4, 8, 6, 10, 12, 11, ...
A121716 lists its fixed points `n` (`b(n) = n`), which are also the fixed points of the inverse
A121713 and of the other permutations named: 1, 2, 14, 16, 25, 28, 85, 163, 237.

Conjecture (R. Zumkeller, OEIS %C): the sequence is finite, i.e. `b` has finitely many fixed
points. Recomputed in Python for `n < 60000`: the greedy rule reproduces A121711's data and
gives exactly the nine listed fixed points.

The greedy search is bounded. Among the multiples `j(s+1)`, `1 ≤ j ≤ (number of used values)
+ 1`, one is unused, and it satisfies the condition: `gcd(s+1, j(s+1)) = s + 1 >
gcd(s, j(s+1)+1)`, because `gcd(s, ·) ≤ s` for `s ≥ 1`. So searching
`List.range ((len + 2)(s + 1) + 1)` always succeeds and finds the least such value. Checked in Lean (`decide`):
`b(1..16)` matches A121711's data.
-/

namespace OMA.S_oeis_a121716

/-- `terms k = [b(k+1), ..., b(1)]` for A121711, most recent first. -/
def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 =>
    let l := terms k
    let s := l.sum
    ((List.range ((l.length + 2) * (s + 1) + 1)).find?
      (fun m => 0 < m ∧ m ∉ l ∧ Nat.gcd s (m + 1) < Nat.gcd (s + 1) m)).getD 0 :: l

/-- A121711(n) for `n ≥ 1`. -/
def b (n : ℕ) : ℕ := (terms (n - 1)).headD 0

theorem main : {n : ℕ | 1 ≤ n ∧ b n = n}.Finite := by
  sorry

end OMA.S_oeis_a121716
