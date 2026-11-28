import Mathlib

/-!
# A389364: Harshad numbers h (terms of A005349) such that A389235(h) + 2 = A055642(h) and A385105(h) is a 2 digit number with digit sum 10.

Source: https://oeis.org/A389364 (OEIS Foundation, CC BY-SA 4.0).
Credit: @Solfanbtc

Definitions (OEIS): h is a Harshad number if it is divisible by its digit sum (A005349).
A389235(h) is the number of Harshad algorithm steps (divide by the digit sum) that can be done
starting with h, stopping at a non-Harshad number or at a power of 10; A385105(h), the Harshad
root, is the number where this stops. A055642(h) is the number of decimal digits.

Conjecture (OEIS): 9723402 and 74401740 are the last terms with really new digits not seen before
in the sequence. Onward trivial terms are only previous terms multiplied by 10^x.

Formalization notes.
* A term is "trivial" if it is an earlier term multiplied by 10^x with x ≥ 1 (the entry: such
  multiples keep the defining property). The conjecture says that the non-trivial terms
  h ≥ 9723402 are exactly 9723402 and 74401740.
* The Harshad algorithm is run with fuel h: while the current value is not a power of 10, each
  step divides it by a digit sum ≥ 2, so at most log₂ h steps happen and the fuel is never
  exhausted.
* Python: the definition reproduces the 17 listed terms (and the example chain 74401740 →
  2755620 → ... → 28 with 6 steps). Below 10^7 the non-trivial terms ≥ 10^6 are 2755620,
  7348320 and 9723402; 74401740 is a term and is non-trivial (7440174 is not a term).
-/

namespace OMA.S_oeis_a389364

/-- Decimal digit sum. -/
def digitSum (n : ℕ) : ℕ := (Nat.digits 10 n).sum

/-- n is a power of 10 (including 1 = 10^0). -/
def IsPow10 (n : ℕ) : Prop := n ≠ 0 ∧ n = 10 ^ Nat.log 10 n

instance (n : ℕ) : Decidable (IsPow10 n) := by unfold IsPow10; infer_instance

/-- Run the Harshad algorithm with the given fuel: (number of steps, stopping value). -/
def run : ℕ → ℕ → ℕ × ℕ
  | 0, n => (0, n)
  | fuel + 1, n =>
    if IsPow10 n ∨ n % digitSum n ≠ 0 then (0, n)
    else let r := run fuel (n / digitSum n); (r.1 + 1, r.2)

/-- A389235(h): the number of Harshad steps. -/
def steps (h : ℕ) : ℕ := (run h h).1

/-- A385105(h): the Harshad root. -/
def root (h : ℕ) : ℕ := (run h h).2

/-- h is a term of A389364. -/
def IsTerm (h : ℕ) : Prop :=
  0 < h ∧ h % digitSum h = 0 ∧ steps h + 2 = (Nat.digits 10 h).length ∧
    10 ≤ root h ∧ root h ≤ 99 ∧ digitSum (root h) = 10

/-- h is a trivial term: an earlier term times 10^x, x ≥ 1. -/
def IsTrivial (h : ℕ) : Prop := ∃ h' x, IsTerm h' ∧ 1 ≤ x ∧ h = h' * 10 ^ x

theorem main : {h | IsTerm h ∧ ¬ IsTrivial h ∧ 9723402 ≤ h} = {9723402, 74401740} := by
  sorry

end OMA.S_oeis_a389364
