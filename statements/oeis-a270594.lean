import Mathlib

/-!
# A270594: Number of ordered ways to write n as the sum of a triangular number, a positive square and the square of a generalized pentagonal number (A001318).

Source: https://oeis.org/A270594 (Zhi-Wei Sun; OEIS Foundation, CC BY-SA 4.0).
Credit: @Solfanbtc

Conjecture (OEIS, part (i)): a(n) > 0 for all n > 0, and a(n) = 1 only for n = 1, 3, 21, 24, 48,
90, 138, 213, 283, 462, 468, 567, 573, 1998, 2068, 2488, 2687, 5208, 5547, 5638, 6093, 6492, 6548,
6717, 7538, 7731, 8522, 14763, 16222, 17143, 24958, 26148.

Formalization notes.
* a(n) counts the ordered triples (t, s, p) of values with t a triangular number k(k+1)/2
  (k ≥ 0), s a positive square y^2 (y ≥ 1) and p the square of a generalized pentagonal number
  z(3z-1)/2 (z ∈ ℤ, which lists each generalized pentagonal number 0, 1, 2, 5, 7, ... exactly
  once), with t + s + p = n. The parameters k, y and |z| are at most n, so a(n) is a finite
  count over k, y ≤ n and -n ≤ z ≤ n, written z = i - n with i ≤ 2n (distinct parameters give
  distinct values).
* "a(n) = 1 only for n in the list" together with the data (each listed n has a(n) = 1) is the
  equivalence: for n > 0, a(n) = 1 iff n is in the list.
* Part (ii) of the same comment, a separate claim that about ninety polynomials P(x, y, z)
  each represent every natural number, is not stated here. It is an independent list of claims,
  and some of its entries contain apparent typos (e.g. "pen(y)^2+2pen(y)+z(3z+2)").
* A python computation reproduces the 34 listed terms and finds, for 1 ≤ n ≤ 30000, no n with
  a(n) = 0 and exactly the listed n with a(n) = 1.
-/

namespace OMA.S_oeis_a270594

/-- A270594(n): the number of (k, y, z) with k ≥ 0, y ≥ 1, z ∈ ℤ and
k(k+1)/2 + y^2 + (z(3z-1)/2)^2 = n. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (n + 1) ×ˢ Finset.Icc 1 n ×ˢ Finset.range (2 * n + 1)).filter
    fun q : ℕ × ℕ × ℕ =>
      let z : ℤ := (q.2.2 : ℤ) - n
      ((q.1 * (q.1 + 1) / 2 + q.2.1 ^ 2 : ℕ) : ℤ) + (z * (3 * z - 1) / 2) ^ 2 = n).card

/-- The exceptional n with a(n) = 1. -/
def exceptions : Finset ℕ :=
  {1, 3, 21, 24, 48, 90, 138, 213, 283, 462, 468, 567, 573, 1998, 2068, 2488, 2687, 5208, 5547,
    5638, 6093, 6492, 6548, 6717, 7538, 7731, 8522, 14763, 16222, 17143, 24958, 26148}

theorem main : ∀ n : ℕ, 0 < n → 0 < a n ∧ (a n = 1 ↔ n ∈ exceptions) := by
  sorry

end OMA.S_oeis_a270594
