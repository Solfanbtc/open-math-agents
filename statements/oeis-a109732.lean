import Mathlib

/-!
# A109732: a(1) = 1; for n > 1, a(n) is the smallest number not already present which is entailed by the rules (i) k present => 2k+1 present; (ii) 3k present => k present.

Source: https://oeis.org/A109732
Credit: @Solfanbtc

The numbers entailed by the rules are exactly the smallest set containing `1` and closed under
(i) `k ↦ 2k + 1` and (ii) `3k ↦ k`: the inductive predicate `Present` below. The sequence lists
this set (each entailed number is eventually the smallest one not yet listed, since only finitely
many numbers are smaller), so its set of terms is `{m | Present m}`. Equivalently (Max Alekseyev),
`m` is present iff `m` can be transformed into `1` by the maps `m ↦ (m - 1)/2` (inverse of (i))
and `m ↦ 3m` (inverse of (ii)). Every term is odd.
Python: every odd `m < 3000` is present (bounded forward search from `1`), and all terms of
%S, %T, %U are.

Question (Alf van der Poorten), with the entry's expectation "this seems very likely": every odd
number occurs in the sequence. Stated: every odd `m` is `Present`. (Alekseyev: this would follow
from the `3x - 1` analogue of the Collatz conjecture.)
-/

namespace OMA.S_oeis_a109732

/-- The numbers entailed by the rules, starting from `1`. -/
inductive Present : ℕ → Prop
  | one : Present 1
  | double_add_one (k : ℕ) : Present k → Present (2 * k + 1)
  | div_three (k : ℕ) : Present (3 * k) → Present k

/-- Every odd number occurs in A109732. -/
theorem main : ∀ m : ℕ, Odd m → Present m := by
  sorry

end OMA.S_oeis_a109732
