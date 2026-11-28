import Mathlib

/-!
# A113604: Define f(k) = k + sum of digits of k. a(n) is the first prime that results by applying f zero or more times to n, or 0 if no such prime exists.

Source: https://oeis.org/A113604
Credit: @Solfanbtc

`f(k) = k + (sum of the decimal digits of k)`. The name says "digits of n", but the example
`f(4) = 8, f(8) = 16, f(16) = 16 + 1 + 6 = 23` and the PARI program use the digits of `k`.
`a(n)` (offset 1) is the first prime among `n, f(n), f(f(n)), ...`, or `0` if there is none.
Since `f(k) ≡ 2k (mod 3)`, multiples of 3 stay multiples of 3, hence `a(n) = 0` for `n > 3`
with `3 ∣ n`.

Conjecture (OEIS %C): `a(n) = 0` only if `n ≡ 0 (mod 3)`. That is, for every `n ≥ 1` with
`3 ∤ n`, some iterate `f^[j](n)` (`j ≥ 0`) is prime. Checked in Python for `n ≤ 20000`.
-/

namespace OMA.S_oeis_a113604

/-- `f(k) = k + digitsum(k)`. -/
def f (k : ℕ) : ℕ := k + (Nat.digits 10 k).sum

theorem main : ∀ n : ℕ, 1 ≤ n → ¬ 3 ∣ n → ∃ j : ℕ, (f^[j] n).Prime := by
  sorry

end OMA.S_oeis_a113604
