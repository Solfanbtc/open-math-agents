import Mathlib

/-!
# A267610: Total number of OFF (white) cells after n iterations of the "Rule 182" elementary cellular automaton starting with a single ON (black) cell.

Source: https://oeis.org/A267610 (Robert Price, 2016; conjectures by Gus Wiseman, Mar 30 2019,
and John Tyler Rascoe, Jul 08 2024; OEIS Foundation, CC BY-SA 4.0).
Credit: @Solfanbtc

Conjectures (OEIS):
1. (Wiseman) a(n) = A267700(n) - n.
2. (Rascoe) G.f.: (1/x)*(A(x)/x - (x+1)/(1-x)^2) where A(x) is the g.f. for A006046.
3. (Wiseman, comment "it appears that") a(n) is also the number of increasing
   binary-containment pairs of distinct positive integers up to n + 1, a pair {i, j} being a
   binary containment if the positions of 1's in the binary expansion of i are a subset of
   those of j.

Formalization notes.
* Automaton conventions as in the merged statements of the other elementary automata (e.g.
  OMAStatements/S_oeis_a266221.lean): Wolfram's code (new cell = bit 4l + 2c + r of 182), stage 0
  has only cell 0 ON, the rule is applied on all of ℤ, stage t is counted on the cells -t..t,
  and a(n) is the total number of OFF cells over stages 0..n, as in the entry's program.
* Conjecture 1, read literally, fails at n = 2: A267700(2) - 2 = 0, but a(2) = 2 (A267700 starts
  0, 1, 2, 5, 6, 9, ...). It holds with the index shifted by one, a(n) = A267700(n+1) - (n+1);
  the companion comment in A267700, "a(n) = A267610(n) + n", is the same identity with A267610
  read with offset 1. This minimal fix is what is stated.
* A267700 is defined in its entry through a cellular automaton tree. We use its
  characterization as the partial sums of A038573(k) = 2^(number of 1's in binary k) - 1, a
  comment of A267700 that the entry records as proved (N. J. A. Sloane, Jan 23 2016: "All the
  above conjectures are true!").
* A006046(n) = Σ_{k<n} 2^(number of 1's in binary k) (offset 0: 0, 1, 3, 5, 9, ...). The g.f.
  identity Σ a(n) x^n = (1/x)(A(x)/x - (x+1)/(1-x)^2) is stated, equivalently, after multiplying
  by x^2 (1-x)^2: x^2 (1-x)^2 Σ a(n) x^n = (1-x)^2 A(x) - x(1+x) in ℤ⟦X⟧.
* Binary containment of i in j is `i &&& j = i`; pairs are 1 ≤ i < j ≤ n + 1.
* Python: the automaton reproduces the 58 listed terms, and the three statements hold for
  n < 200.
-/

namespace OMA.S_oeis_a267610

open PowerSeries

/-- Wolfram's code: the new cell is bit 4l + 2c + r of the rule number. -/
def eca (rule : ℕ) (l c r : Bool) : Bool := Nat.testBit rule (4 * l.toNat + 2 * c.toNat + r.toNat)

/-- Stage t of Rule 182 from a single ON cell at 0. -/
def state : ℕ → ℤ → Bool
  | 0, i => decide (i = 0)
  | t + 1, i => eca 182 (state t (i - 1)) (state t i) (state t (i + 1))

/-- The number of OFF cells of stage t among the cells -t..t. -/
def white (t : ℕ) : ℕ :=
  ((Finset.range (2 * t + 1)).filter fun i : ℕ => state t ((i : ℤ) - (t : ℤ)) = false).card

/-- A267610(n): the total number of OFF cells in stages 0..n. -/
def a (n : ℕ) : ℕ := ∑ t ∈ Finset.range (n + 1), white t

/-- Number of 1's in the binary expansion. -/
def binWeight (k : ℕ) : ℕ := (Nat.digits 2 k).sum

/-- A267700(m), as the partial sums of A038573(k) = 2^binWeight(k) - 1. -/
def a267700 (m : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 m, (2 ^ binWeight k - 1)

/-- A006046(n) = Σ_{k<n} 2^binWeight(k). -/
def a006046 (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, 2 ^ binWeight k

theorem main :
    (∀ n : ℕ, (a n : ℤ) = a267700 (n + 1) - (n + 1)) ∧
    (X ^ 2 * (1 - X) ^ 2 * mk (fun n => (a n : ℤ)) =
      (1 - X) ^ 2 * mk (fun n => (a006046 n : ℤ)) - X * (1 + X)) ∧
    (∀ n : ℕ, a n =
      ((Finset.Icc 1 (n + 1) ×ˢ Finset.Icc 1 (n + 1)).filter
        (fun p => p.1 < p.2 ∧ p.1 &&& p.2 = p.1)).card) := by
  sorry

end OMA.S_oeis_a267610
