import Mathlib

/-!
# A119506: The e-th digit of e where the digit value of 0 is interpreted as decimal 10.

Source: https://oeis.org/A119506
Credit: @Solfanbtc

Number the decimal digits of `e = 2.718281828...` from position 1 (the leading `2`), so the
digit at position `i` is `d(i) = floor(e * 10^(i-1)) mod 10`. Then `a(i) = d(d(i))`, where a
digit value 0 is read as position 10 (offset 1; `a(1) = d(2) = 7`). Since only positions
1..10 are used, `a(i)` is one of 1, 2, 7, 8.

Conjecture (entry comment): the sequence is non-repeating and infinite. It is infinite by
definition; non-repeating is read, as for decimal expansions, as not eventually periodic.
That is what is stated. This does not follow from the irrationality of `e`, since the map
`d ↦ d(d)` is not injective. A python check with exact rationals reproduces %S, %T, %U.
-/

namespace OMA.S_oeis_a119506

/-- The digit of `e` at position `i ≥ 1` (position 1 is the integer part 2). -/
noncomputable def d (i : ℕ) : ℕ := ⌊Real.exp 1 * 10 ^ (i - 1)⌋.toNat % 10

/-- `a(i) = d(d(i))`, with digit value 0 read as position 10. -/
noncomputable def a (i : ℕ) : ℕ := d (if d i = 0 then 10 else d i)

/-- Conjecture: A119506 is not eventually periodic. -/
theorem main : ¬ ∃ N p : ℕ, 0 < p ∧ ∀ i : ℕ, N ≤ i → a (i + p) = a i := by
  sorry

end OMA.S_oeis_a119506
