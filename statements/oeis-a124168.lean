import Mathlib

/-!
# A124168: Union of all n-Fibonacci sequences, that is, all sequences s(0) = s(1) = ... = s(n-2) = 0, s(n-1) = 1 and for k >= n, s(k) = s(k-1) + ... + s(k-n).

Source: https://oeis.org/A124168
Credit: @Solfanbtc

For `n ≥ 2` the `n`-step Fibonacci sequence is `s_n(0) = ... = s_n(n-2) = 0`, `s_n(n-1) = 1`, and
`s_n(k) = s_n(k-1) + ... + s_n(k-n)` for `k ≥ n`. It begins with the powers of two
`1, 1, 2, 4, ..., 2^(n-1)`.

Conjecture (T. D. Noe and J. V. Post, OEIS %C): the only positive terms common to two distinct
`n`-step Fibonacci sequences are the powers of 2 that begin each sequence, and 13 (in the 2- and
3-step sequences) and 504 (in the 3- and 7-step sequences). The entry adds that perhaps 8 (in the 2- and 4-step
sequences) should also be included. Without 8 the claim is false at once, since 8 is a Fibonacci number
and an initial term of the 4-step sequence. So we state the corrected version with exceptions
`{8, 13, 504}`.

Formally, for `2 ≤ m < n`, a common positive term is either `2^i` with `i ≤ m - 1` (an initial
term of both sequences) or one of 8, 13, 504. Brute force in Python, `n < 64` and values up to
`10^18`: the only other common terms are 8 (2-step with every `n ≥ 4`), 13 (2, 3) and 504 (3, 7).
-/

namespace OMA.S_oeis_a124168

/-- The `n`-step Fibonacci sequence `s_n(k)`. -/
def s (n : ℕ) : ℕ → ℕ
  | k =>
    if h : k + 1 < n then 0
    else if k + 1 = n then 1
    else ∑ j : Fin n, s n (k - 1 - j)
termination_by k => k
decreasing_by omega

theorem main : ∀ m n : ℕ, 2 ≤ m → m < n → ∀ x : ℕ, 0 < x →
    (∃ k, s m k = x) → (∃ k, s n k = x) →
    (∃ i, i ≤ m - 1 ∧ x = 2 ^ i) ∨ x ∈ ({8, 13, 504} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a124168
