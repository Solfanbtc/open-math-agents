import Mathlib

/-!
# A358151: Earliest infinite sequence of distinct integers on a square spiral such that every number equals the sum of its eight adjacent neighbors.

Source: https://oeis.org/A358151 (Scott R. Shannon and Eric Angelini; OEIS Foundation,
CC BY-SA 4.0).
Credit: @Solfanbtc

Definition (OEIS): the earliest infinite sequence of distinct integers placed on a square
spiral such that every number equals the sum of its eight adjacent neighbors, where "earliest"
uses the order by magnitude with a positive number before its negative: 0, 1, -1, 2, -2, ....

Conjecture (OEIS): the sequence is a permutation of the integers.

Formalization notes.
* The square spiral, as in the entry's picture: a(0) at the origin, then 1 step E, 1 N, 2 W,
  2 S, 3 E, 3 N, 4 W, ... (so a(1) = 1 is E of a(0) = 0, a(2) = -1 is NE of it, and a(9) = -5
  starts the third E run). `pos n` is the cell of a(n).
* A sequence a : ℕ → ℤ is valid if it is injective and, for every n, a(n) equals the sum of the
  values on the eight cells adjacent (including diagonally) to pos n. The indices of those cells
  are below (2n+3)^2 (cell pos n is at most n steps from the origin), so the sum is over that
  finite range.
* "Earliest" is the lexicographic minimum for the order given by `rank` (0 ↦ 0, x > 0 ↦ 2x-1,
  x < 0 ↦ -2x): a valid sequence a such that every valid b agreeing with a before index n has
  rank (a n) ≤ rank (b n). The entry's selection rules (which look ahead so the sequence can be
  continued forever) compute exactly this sequence. The set of valid sequences is closed in the
  product topology, so the minimum exists as soon as one valid sequence exists. The entry
  asserts that one does ("earliest infinite sequence"), so the statement includes existence.
* "Permutation of the integers": n ↦ a(n) is a bijection ℕ → ℤ.
* Lean #eval of `pos` on n < 25 gives the cells of the entry's 5 × 6 picture.
-/

namespace OMA.S_oeis_a358151

/-- Unit steps E, N, W, S. -/
def dir (m : ℕ) : ℤ × ℤ :=
  if m % 4 = 0 then (1, 0) else if m % 4 = 1 then (0, 1) else if m % 4 = 2 then (-1, 0)
  else (0, -1)

/-- The spiral's steps: run m has length m/2 + 1 in direction dir m. -/
def spiralSteps (R : ℕ) : List (ℤ × ℤ) :=
  (List.range R).flatMap fun m => List.replicate (m / 2 + 1) (dir m)

/-- The cell of a(n). -/
def pos (n : ℕ) : ℤ × ℤ := ((spiralSteps (2 * n + 2)).take n).sum

/-- The eight neighbor offsets. -/
def nbrOffsets : List (ℤ × ℤ) := [(1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1), (1, -1)]

/-- Valid: distinct values, each equal to the sum of its eight neighbors. -/
def Valid (a : ℕ → ℤ) : Prop :=
  Function.Injective a ∧ ∀ n, a n =
    ∑ m ∈ (Finset.range ((2 * n + 3) ^ 2)).filter (fun m => pos m - pos n ∈ nbrOffsets), a m

/-- The order 0, 1, -1, 2, -2, ...: position of x in it. -/
def rank (x : ℤ) : ℕ := if 0 < x then 2 * x.toNat - 1 else 2 * (-x).toNat

/-- `a` is the earliest valid sequence. -/
def IsEarliest (a : ℕ → ℤ) : Prop :=
  Valid a ∧ ∀ b, Valid b → ∀ n, (∀ m, m < n → b m = a m) → rank (a n) ≤ rank (b n)

theorem main : (∃ a, IsEarliest a) ∧ ∀ a, IsEarliest a → Function.Bijective a := by
  sorry

end OMA.S_oeis_a358151
