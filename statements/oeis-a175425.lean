import Mathlib

/-!
# A175425: The smallest number m which needs n iterations of the map x->A175420(x) to reach a single-digit number.

Source: https://oeis.org/A175425 (Jaroslav Krizek; OEIS Foundation, CC BY-SA 4.0). A175420 is the
map r ↦ ((d_0^d_1)^d_2)^..., where r = Σ_{i≥0} d_i 10^i (A175419); single-digit numbers are fixed.
Example: 33 → 3^3 = 27 → 7^2 = 49 → 9^4 = 6561 → ((1^6)^5)^6 = 1, so a(4) = 33.
Credit: @Solfanbtc

Conjecture (OEIS): "sequence a(n) is finite for n = natural number, a(n) = 25 for n = infinity.
See A175424." That is, the sequence has finitely many terms (data: 0, 10, 24, 27, 33 for
n = 0..4; A175424 conjectures that at most 4 iterations are ever needed), and 25 is the smallest
number that never reaches a single-digit number (25 → 5^2 = 25 is a fixed point).

Formalization notes.
* `f r` is the power tower ((d_0^d_1)^d_2)^... over the decimal digits of r, least significant
  first (f r = r for r < 10). For d_0 = 0 the tower is 0 or 1, whatever the convention for
  0^0, so step counts do not depend on it; Lean's 0^0 = 1 is used.
* Part 1 (the sequence is finite, with the data's last term at n = 4): every number that reaches
  a single-digit number under iteration of f does so within 4 iterations.
* Part 2 (a(∞) = 25): 25 is the least m all of whose iterates have at least two digits.
* Python check below 3000: every number whose iterates stay below 200000 decimal digits either
  reaches a single digit within 4 steps or never does; the step-count records are 0, 10, 24,
  27, 33, and the least non-terminating number is 25. The remaining 128 numbers pass through
  astronomically large values, which collapse to 1 as soon as a 0 digit appears; these were not
  checked.
-/

namespace OMA.S_oeis_a175425

/-- A175420: the power tower of the decimal digits, least significant digit at the bottom. -/
def f (r : ℕ) : ℕ :=
  match Nat.digits 10 r with
  | [] => 0
  | d :: ds => ds.foldl (fun x e => x ^ e) d

theorem main :
    (∀ m : ℕ, (∃ j, f^[j] m < 10) → ∃ j, j ≤ 4 ∧ f^[j] m < 10) ∧
    IsLeast {m : ℕ | ∀ j, 10 ≤ f^[j] m} 25 := by
  sorry

end OMA.S_oeis_a175425
