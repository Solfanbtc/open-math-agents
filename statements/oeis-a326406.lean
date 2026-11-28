import Mathlib

/-!
# A326406: Minesweeper sequence of positive integers arranged on a 2D grid along a triangular maze.

Source: https://oeis.org/A326406
Credit: @Solfanbtc

Claim (entry comment): the set of n such that a(n) = 4 is unbounded (conjectured). (The entry also
conjectures a(n) < 5 separately; that claim is not part of this statement.)

Definitions (entry comments and example).
* The positive integers are written on the grid cells (r, c), r, c ≥ 0 (row r, column c, 1 in the
  top left corner), along the triangular maze of A056023: diagonal d = r + c holds
  d(d+1)/2 + 1, ..., (d+1)(d+2)/2, read from the top (row 0) downwards when d is odd and from the
  bottom (column 0) upwards when d is even. So cell (r, c) holds d(d+1)/2 + k + 1 with
  k = r for odd d and k = c for even d. Example: rows 1 2 6 7 ..., 3 5 8 14 ..., 4 9 13 ..., as in
  the entry.
* a(n) = -1 if n is prime; otherwise a(n) is the number of primes in the (up to 8) grid cells
  adjacent to n, horizontally, vertically or diagonally.
The statement is that infinitely many n (equivalently arbitrarily large n) are nonprime with
exactly 4 prime neighbours. A python check reproduces the 29 listed terms and finds 53 such n below
70000 (the largest 69375).
-/

namespace OMA.S_oeis_a326406

/-- The number written in cell (r, c). -/
def val (r c : ℕ) : ℕ :=
  let d := r + c
  d * (d + 1) / 2 + (if d % 2 = 1 then r else c) + 1

/-- Number of primes among the cells adjacent to (r, c). -/
def primeNeighbours (r c : ℕ) : ℕ :=
  ((Finset.range 3 ×ˢ Finset.range 3).filter fun ij : ℕ × ℕ =>
    ij ≠ (1, 1) ∧ 1 ≤ r + ij.1 ∧ 1 ≤ c + ij.2 ∧ (val (r + ij.1 - 1) (c + ij.2 - 1)).Prime).card

/-- a(n) = 4: n is not prime and has exactly 4 prime neighbours. -/
def IsFour (n : ℕ) : Prop := ∃ r c : ℕ, val r c = n ∧ ¬ n.Prime ∧ primeNeighbours r c = 4

theorem main : {n : ℕ | IsFour n}.Infinite := by
  sorry

end OMA.S_oeis_a326406
