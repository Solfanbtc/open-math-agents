import Mathlib

/-!
# A159629: Slowest increasing sequence beginning with a(1)=4 such that A002828(a(n)) = A002828(n).

Source: https://oeis.org/A159629 (OEIS Foundation, CC BY-SA 4.0). A002828(n): the least number of
squares that add up to n.
Credit: @Solfanbtc

Definition (OEIS): a(1) = 4 and a(n+1) = min { l > a(n) : A002828(l) = A002828(n+1) }.

Conjecture (OEIS): For every m > 2 there exists a minimum index N(m) such that the minimal
increasing recursive sequence S_m(n) beginning with m^2 with the condition
A002828(S_m(n)) = A002828(n) coincides with a(n) for all n > N.

Formalization notes.
* A002828(n) is the least k such that n is a sum of k squares (of natural numbers); it is at
  most 4 by Lagrange's theorem.
* S_m(1) = m^2 and S_m(n+1) = min { l > S_m(n) : A002828(l) = A002828(n+1) }, so a = S_2. Each
  minimum exists, since each of the values 1, 2, 3, 4 of A002828 is taken infinitely often.
  `S m k` below is S_m(k+1) (index shifted to start at 0).
* "There exists a minimum index N(m) with coincidence for all n > N" is the existence of such an
  N (the minimum then exists automatically).
* Python: the recursion reproduces the 24 listed terms; for m = 3..9 the sequences S_m coincide
  with a from n = 16, 16, 36, 36, 49, 361, 361 on, among the first 20000 terms.
-/

namespace OMA.S_oeis_a159629

/-- A002828(n): the least number of squares summing to n. -/
noncomputable def numSquares (n : ℕ) : ℕ :=
  sInf {k | ∃ f : Fin k → ℕ, ∑ i, f i ^ 2 = n}

/-- `S m k` = S_m(k+1): S_m(1) = m^2, S_m(n+1) = least l > S_m(n) with
A002828(l) = A002828(n+1). -/
noncomputable def S (m : ℕ) : ℕ → ℕ
  | 0 => m ^ 2
  | k + 1 => sInf {l | S m k < l ∧ numSquares l = numSquares (k + 2)}

theorem main : ∀ m : ℕ, 2 < m → ∃ N : ℕ, ∀ k : ℕ, N ≤ k → S m k = S 2 k := by
  sorry

end OMA.S_oeis_a159629
