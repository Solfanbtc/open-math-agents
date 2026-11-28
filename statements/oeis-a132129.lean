import Mathlib

/-!
# A132129: Largest prime with distinct digits when written in base n.

Source: https://oeis.org/A132129
Credit: @Solfanbtc

For `n ≥ 2` (offset 2), `a(n)` is the largest prime whose base-`n` digits are pairwise distinct.
There are at most `n` such digits, so the set is finite and `a(n)` exists (`2` is in it). E.g.
`a(9) = 42373937 = 87654102_9`.

R. J. Mathar and E. M. Schmidt (OEIS %C) show that for `n > 3`, `a(n)` has at most `n - 1` digits
in base `n`: a number using all `n` digits is divisible by `n - 1` (for even `n`) or by `(n-1)/2`
(for odd `n`). Conjecture (E. M. Schmidt, Oct 26 2014): for `n > 3`, `a(n)` has exactly `n - 1`
digits in base `n`. Data checked by Schmidt for `n ≤ 200` (b-file).
-/

namespace OMA.S_oeis_a132129

/-- A132129(n): the largest prime with distinct base-`n` digits. -/
noncomputable def a (n : ℕ) : ℕ := sSup {p : ℕ | p.Prime ∧ (Nat.digits n p).Nodup}

theorem main : ∀ n : ℕ, 3 < n → (Nat.digits n (a n)).length = n - 1 := by
  sorry

end OMA.S_oeis_a132129
