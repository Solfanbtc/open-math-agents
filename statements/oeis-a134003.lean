import Mathlib

/-!
# A134003: Positive integers n for which n^2+(n+5)^2 is prime.

Source: https://oeis.org/A134003
Credit: @Solfanbtc

Conjecture (OEIS %C, verified there up to `n = 500`): if `n` is in this sequence, i.e.
`n^2 + (n+5)^2` is prime, then `n(n+5) = a(a+5) + b(b+5)` is not solvable. The comment says "in
integers", but the solution `a = 0, b = n` is trivial, so the intended meaning is positive integers
`a, b ≥ 1`. This is how the complementary sequence A134002 is defined ("solvable in positive
integers"). Checked in Python for `n < 3000`.
-/

namespace OMA.S_oeis_a134003

theorem main : ∀ n : ℕ, 1 ≤ n → (n ^ 2 + (n + 5) ^ 2).Prime →
    ¬ ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ n * (n + 5) = a * (a + 5) + b * (b + 5) := by
  sorry

end OMA.S_oeis_a134003
