import Mathlib

/-!
# A363938: Lexicographically earliest sequence of numbers in a hexagonal spiral such that their neighbors have no common prime factor.

Source: https://oeis.org/A363938 (conjecture by Scott R. Shannon, Jul 11 2026; OEIS Foundation,
CC BY-SA 4.0). Variation of A257339 on a hexagonal spiral.
Credit: @Solfanbtc

Conjecture (OEIS): the sequence contains all positive numbers.

Formalization notes.
* Hexagonal cells use axial coordinates (q, r) with the six neighbor directions
  E = (1,0), NE = (1,-1), NW = (0,-1), W = (-1,0), SW = (-1,1), SE = (0,1). The spiral of the
  entry's picture: cell 1 is the origin; ring k ≥ 1 starts one step E of the last cell of ring
  k-1 and continues with k-1 steps NE, then k steps each NW, W, SW, SE and E (6k cells per
  ring). So 2 is E of 1, 3 is NE of 1, ..., 7 is SE of 1, and 8 is E of 7.
* As the example explains (a(11) = 8 is the smallest unused number coprime to its already placed
  neighbors 3 and 13), a(n) is the least positive integer, not used before, that is coprime to
  every earlier term in a neighboring cell. Such a number always exists (e.g. 1 + the product
  of the neighbors times a number above all used terms), so the lexicographically earliest
  sequence is this greedy one. It is given by its specification `IsA363938`, which determines it
  uniquely (each term is a least element). Indices are the OEIS ones (offset 1).
* Python: this spiral and rule reproduce the 26 listed terms (and the picture), and the first
  20000 terms contain every integer below 11082.
-/

namespace OMA.S_oeis_a363938

/-- Directions E, NE, NW, W, SW, SE. -/
def dE : ℤ × ℤ := (1, 0)
def dNE : ℤ × ℤ := (1, -1)
def dNW : ℤ × ℤ := (0, -1)
def dW : ℤ × ℤ := (-1, 0)
def dSW : ℤ × ℤ := (-1, 1)
def dSE : ℤ × ℤ := (0, 1)

/-- The steps that enter and traverse ring k ≥ 1 (6k steps). -/
def ringSteps (k : ℕ) : List (ℤ × ℤ) :=
  dE :: (List.replicate (k - 1) dNE ++ List.replicate k dNW ++ List.replicate k dW ++
    List.replicate k dSW ++ List.replicate k dSE ++ List.replicate k dE)

/-- The steps of rings 1, ..., K. -/
def allSteps (K : ℕ) : List (ℤ × ℤ) := (List.range K).flatMap fun i => ringSteps (i + 1)

/-- Cell of the n-th term (n ≥ 1): the sum of the first n - 1 steps. -/
def pos (n : ℕ) : ℤ × ℤ := ((allSteps n).take (n - 1)).sum

/-- Hexagonal adjacency. -/
def Adj (p q : ℤ × ℤ) : Prop := q - p ∈ [dE, dNE, dNW, dW, dSW, dSE]

/-- The greedy specification of A363938. -/
def IsA363938 (a : ℕ → ℕ) : Prop :=
  ∀ n, 1 ≤ n →
    0 < a n ∧ (∀ m, 1 ≤ m → m < n → a m ≠ a n) ∧
    (∀ m, 1 ≤ m → m < n → Adj (pos m) (pos n) → Nat.Coprime (a m) (a n)) ∧
    ∀ k, 0 < k → k < a n → (∀ m, 1 ≤ m → m < n → a m ≠ k) →
      ∃ m, 1 ≤ m ∧ m < n ∧ Adj (pos m) (pos n) ∧ ¬ Nat.Coprime (a m) k

theorem main : ∀ a : ℕ → ℕ, IsA363938 a → ∀ k, 0 < k → ∃ n, 1 ≤ n ∧ a n = k := by
  sorry

end OMA.S_oeis_a363938
