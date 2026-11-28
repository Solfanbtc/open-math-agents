import Mathlib

/-!
# A272586: Number of active (ON, black) cells at stage 2^n-1 of the two-dimensional cellular automaton defined by "Rule 507", based on the 5-celled von Neumann neighborhood.

Source: https://oeis.org/A272586 (Robert Price, May 03 2016; conjectures by Lars Blomberg and
Colin Barker, Jul 08 2016; OEIS Foundation, CC BY-SA 4.0).
Credit: @Solfanbtc

Conjectures (OEIS):
* (Blomberg) a(n) = (11*4^n-12*2^n-8)/3, n>1.
* (Barker) a(n) = 7*a(n-1)-14*a(n-2)+8*a(n-3) for n>4.
* (Barker) G.f.: (1-2*x+19*x^2-18*x^3-8*x^4) / ((1-x)*(1-2*x)*(1-4*x)).

Formalization notes (same conventions as the merged statements of the other 5-neighbor
automata, e.g. OMAStatements/S_oeis_a273847.lean):
* Rule numbering: Wolfram's outer totalistic code, as in the entry's program (CAStep with the
  kernel {{0,2,0},{2,1,2},{0,2,0}} and rule[[10 - v]] with rule = IntegerDigits[507, 2, 10]): the
  new state of a cell is bit c + 2s of 507, where c is its own state and s the number of ON
  cells among its four orthogonal neighbors.
* Initial condition: at stage 0 only the origin is ON; each stage applies the rule to every cell
  of ℤ^2 (507 has bit 0 set, so the background turns ON, then OFF, alternately). The program's
  torus of side 257 agrees with the plane for the stages listed.
* Counting: stage t is counted in the square |x|, |y| ≤ t, as the program trims stage t to its
  central (2t+1) × (2t+1) square; a(n) is that count at stage t = 2^n - 1.
* The closed form is multiplied by 3 and stated in ℤ for n > 1; the recurrence is stated in ℤ
  for n > 4; the g.f. identity A(x) = N/D is stated as A * D = N in ℤ⟦X⟧ (D has constant
  term 1).
* Lean #eval gives a(0), a(1), a(2) = 1, 5, 40, as in the data.
-/

namespace OMA.S_oeis_a272586

open PowerSeries

/-- One step of the outer totalistic automaton with code `rule` on the von Neumann
neighborhood. -/
def step (rule : ℕ) (s : ℤ × ℤ → Bool) (p : ℤ × ℤ) : Bool :=
  Nat.testBit rule ((s p).toNat + 2 * ((s (p.1 - 1, p.2)).toNat + (s (p.1 + 1, p.2)).toNat +
    (s (p.1, p.2 - 1)).toNat + (s (p.1, p.2 + 1)).toNat))

/-- Stage t of the automaton started from a single ON cell at the origin. -/
def state (rule : ℕ) : ℕ → ℤ × ℤ → Bool
  | 0 => fun p => decide (p.1 = 0 ∧ p.2 = 0)
  | t + 1 => step rule (state rule t)

/-- The number of ON cells of a stage in the square |x|, |y| ≤ t. -/
def count (s : ℤ × ℤ → Bool) (t : ℕ) : ℕ :=
  ((Finset.range (2 * t + 1) ×ˢ Finset.range (2 * t + 1)).filter fun q =>
    s ((q.1 : ℤ) - t, (q.2 : ℤ) - t) = true).card

/-- A272586(n): ON cells at stage 2^n - 1. -/
def a (n : ℕ) : ℕ := count (state 507 (2 ^ n - 1)) (2 ^ n - 1)

theorem main :
    (∀ n : ℕ, 1 < n → 3 * (a n : ℤ) = 11 * 4 ^ n - 12 * 2 ^ n - 8) ∧
    (∀ n : ℕ, 4 < n → (a n : ℤ) = 7 * a (n - 1) - 14 * a (n - 2) + 8 * a (n - 3)) ∧
    mk (fun n => (a n : ℤ)) * ((1 - X) * (1 - 2 * X) * (1 - 4 * X)) =
      (1 - 2 * X + 19 * X ^ 2 - 18 * X ^ 3 - 8 * X ^ 4 : PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a272586
