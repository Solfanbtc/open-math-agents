import Mathlib

/-!
# A094740: Numbers n such that 4^k n, for k >= 0, are numbers having a unique partition into three positive squares.

Source: https://oeis.org/A094740
Credit: @Solfanbtc

A partition of `m` into three positive squares is a triple `a ≤ b ≤ c` of positive integers with
`a^2 + b^2 + c^2 = m`. The entry lists the `n`, not divisible by 4, such that every `4^k n`
(`k ≥ 0`) has exactly one such partition. The Mathematica program selects counts equal to 1 with
`n mod 4 > 0`. Multiples of 4 such as `12 = 4·3` are excluded: they are the `4^k`-multiples of
smaller terms. A sum of three squares divisible by 4 has all three terms even, so `4m` and `m`
have the same number of partitions, and the condition on all `4^k n` is equivalent to the one
for `n` alone; we state the name's condition as written.

Conjecture (T. D. Noe, OEIS %C): the sequence is complete. That is, the positive integers `n`
with `4 ∤ n` such that every `4^k n` has a unique partition are exactly the 57 listed terms
(the largest is 793). Checked in Python up to `2·10^5`: exactly these 57 numbers.
-/

namespace OMA.S_oeis_a094740

/-- The number of partitions of `m` into three positive squares `a^2 + b^2 + c^2`,
`1 ≤ a ≤ b ≤ c`. -/
def numPartitions (m : ℕ) : ℕ :=
  ((Finset.Icc 1 m ×ˢ Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter
    (fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = m)).card

/-- The listed terms of A094740. -/
def terms : Finset ℕ :=
  {3, 6, 9, 11, 14, 17, 18, 19, 21, 22, 26, 29, 30, 34, 35, 42, 43, 45, 46, 49, 50, 53, 61, 65,
    67, 70, 73, 78, 82, 91, 93, 97, 106, 109, 115, 133, 142, 145, 157, 163, 169, 190, 193,
    202, 205, 235, 253, 265, 277, 298, 397, 403, 427, 442, 445, 505, 793}

theorem main : ∀ n : ℕ, 0 < n →
    ((¬ 4 ∣ n ∧ ∀ k : ℕ, numPartitions (4 ^ k * n) = 1) ↔ n ∈ terms) := by
  sorry

end OMA.S_oeis_a094740
