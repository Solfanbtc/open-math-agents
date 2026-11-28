import Mathlib

/-!
# A129833: a(n) = Sum_{k = 0..n } binomial(n + 1, k + 1)*binomial(n, k)*k!.

Source: https://oeis.org/A129833
Credit: @Solfanbtc

`a(n) = Sum_{k=0..n} binomial(n+1, k+1) binomial(n, k) k!` (offset 0).

Two conjectures (R. J. Mathar, Feb 28 2015), each stated from the least `n` for which all of its
indices are nonnegative:
(1) for `n ≥ 5`: `(n+1) a(n) - n(2n+5) a(n-1) + (n-1)(n^2+6n+3) a(n-2) - (n-2)(3n^2-2) a(n-3)
    + (n-2)(n-3)(3n-4) a(n-4) - (n-4)(n-3)^2 a(n-5) = 0`;
(2) for `n ≥ 3`: `(n+1)(n^2-4n+2) a(n) - n(2n^3-5n^2-6n+3) a(n-1)
    + n(n-1)(n^3-2n^2-2n-2) a(n-2) - (n-2)(n^2-2n-1)(n-1)^2 a(n-3) = 0`.
A python check confirms both for all `n < 60` in these ranges, and the definition reproduces
%S, %T, %U.
-/

namespace OMA.S_oeis_a129833

/-- `a(n) = Sum_{k=0..n} binomial(n+1, k+1) binomial(n, k) k!`. -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), ((n + 1).choose (k + 1) * n.choose k * k.factorial : ℕ)

/-- Mathar's two recurrences for A129833. -/
theorem main :
    (∀ n : ℕ, 5 ≤ n → let m : ℤ := n;
      (m + 1) * a n - m * (2 * m + 5) * a (n - 1) + (m - 1) * (m ^ 2 + 6 * m + 3) * a (n - 2)
        - (m - 2) * (3 * m ^ 2 - 2) * a (n - 3) + (m - 2) * (m - 3) * (3 * m - 4) * a (n - 4)
        - (m - 4) * (m - 3) ^ 2 * a (n - 5) = 0) ∧
    (∀ n : ℕ, 3 ≤ n → let m : ℤ := n;
      (m + 1) * (m ^ 2 - 4 * m + 2) * a n - m * (2 * m ^ 3 - 5 * m ^ 2 - 6 * m + 3) * a (n - 1)
        + m * (m - 1) * (m ^ 3 - 2 * m ^ 2 - 2 * m - 2) * a (n - 2)
        - (m - 2) * (m ^ 2 - 2 * m - 1) * (m - 1) ^ 2 * a (n - 3) = 0) := by
  sorry

end OMA.S_oeis_a129833
