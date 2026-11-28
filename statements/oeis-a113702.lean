import Mathlib

/-!
# A113702: Trajectory of 10 under map k -> A111273(k).

Source: https://oeis.org/A113702
Credit: @Solfanbtc

A111273 (offset 1): `b(n)` is the smallest divisor of the triangular number `T(n) = n(n+1)/2`
not already in the sequence: 1, 3, 2, 5, 15, 7, 4, 6, 9, 11, 22, ... It is a permutation of the
positive integers (proof in A111273 %C). A113702 (offset 0) is the trajectory of 10 under
`k ↦ b(k)`: 10, 11, 22, 23, 12, 13, 91, 161, ...

Conjecture (K. Brockhaus, OEIS %C): the sequence is not periodic. Stated as: it is not
eventually periodic. Since `b` is injective, this is the same as 10 not lying on a cycle of
`b`, so the two readings agree.

In Lean the search for the least unused divisor runs over `List.range (T(n) + 1)`. Such a
divisor always exists, since A111273 is well defined; otherwise the junk value would be 0.
The definitions were evaluated in Lean: they give the listed terms of A111273 and the first
terms of A113702.
-/

namespace OMA.S_oeis_a113702

/-- `terms n = [b(n), ..., b(1)]` for A111273, most recent first (`terms 0 = []`). -/
def terms : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let l := terms n
    let t := (n + 1) * (n + 2) / 2
    ((List.range (t + 1)).find? (fun d => 0 < d ∧ d ∣ t ∧ d ∉ l)).getD 0 :: l

/-- A111273(n) for `n ≥ 1`. -/
def b (n : ℕ) : ℕ := (terms n).headD 0

/-- A113702(i): the trajectory of 10 under `b`. -/
def x (i : ℕ) : ℕ := b^[i] 10

theorem main : ¬ ∃ N T : ℕ, 0 < T ∧ ∀ i ≥ N, x (i + T) = x i := by
  sorry

end OMA.S_oeis_a113702
