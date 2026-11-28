import Mathlib

/-!
# A096369: Triangle read by rows, 0<=k<n: T(n,k) = #{p prime: b(k)=1 and 2^(n-1) <= p=Sum(b(i)*2^i:0<=b(i)<2) < 2^n}.

Source: https://oeis.org/A096369
Credit: @Solfanbtc

`T(n, k)` (`0 ≤ k < n`) is the number of primes `p` with exactly `n` binary digits
(`2^(n-1) ≤ p < 2^n`) whose bit `k` (the coefficient of `2^k`) is `1`, i.e. `p.testBit k`.
Checked with python: this reproduces every term of %S, %T, %U (rows `n = 1..12`);
`T(1, 0) = 0`, and all other listed terms are positive.

Conjecture (in the entry): `T(n, k) > 0` for `n > 1` (and every `0 ≤ k < n`): for every bit
position `k < n` there is an `n`-bit prime whose bit `k` is `1`.
-/

namespace OMA.S_oeis_a096369

/-- For `n > 1` and `k < n`, some prime `p` with `2^(n-1) ≤ p < 2^n` has bit `k` equal to `1`. -/
theorem main : ∀ n k : ℕ, 1 < n → k < n →
    ∃ p : ℕ, p.Prime ∧ 2 ^ (n - 1) ≤ p ∧ p < 2 ^ n ∧ p.testBit k = true := by
  sorry

end OMA.S_oeis_a096369
