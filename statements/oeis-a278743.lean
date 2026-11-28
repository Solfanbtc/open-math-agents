import Mathlib

/-!
# A278743: For a base n>1: consider the lexicographically least strictly increasing sequence cn such that, for any m>0, Sum{k=1..m} cn(k) can

Source: https://oeis.org/A278743
Credit: @Solfanbtc

For a base `n > 1`, `c_n` is the lexicographically least strictly increasing sequence of positive
integers such that every partial sum `Σ_{k ≤ m} c_n(k)` can be computed without carries in base
`n`, i.e. adding `c_n(m)` to `Σ_{k < m} c_n(k)` produces no carry (in every position the two
base-`n` digits add up to less than `n`). The lexicographically least such sequence is the greedy
one (a valid next term always exists: any number whose nonzero digits lie above the digits of the
current sum works), so `c_n(m)` is the least integer `> c_n(m-1)` that adds to the current sum
without carry. E.g. `c_2` is 1, 2, 4, 8, ... and `c_10` is 1, 2, 3, 10, 11, 12, 20, 30, 100, ...
(A278742).

Conjecture (R. Sigrist, OEIS A278743, as corrected Dec 24 2016): for every `n > 1` there are
constants `k_0` and `b` such that `c_n(k + a(n)) = c_n(k) · n^b` for all `k > k_0`, where `a(n)`
is the order of this eventual linearity. We state the existence of a positive period `p`
(`a(n)` being the least one) with constants `k_0, b`. Python3: with this definition the least such
`p` equals the listed `a(n)` for `n = 2..29`.
-/

namespace OMA.S_oeis_a278743

/-- Adding `x` to `S` in base `n` produces no carry. -/
def NoCarry (n S x : ℕ) : Prop := ∀ i : ℕ, S / n ^ i % n + x / n ^ i % n < n

/-- `run n m = (c_n(m), Σ_{k ≤ m} c_n(k))`, with `run n 0 = (0, 0)`. -/
noncomputable def run (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | m + 1 =>
      let x := sInf {x : ℕ | (run n m).1 < x ∧ NoCarry n (run n m).2 x}
      (x, (run n m).2 + x)

/-- `c_n(k)`, `k ≥ 1`. -/
noncomputable def c (n k : ℕ) : ℕ := (run n k).1

/-- Sigrist's conjecture: each `c_n` is eventually linear. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∃ p : ℕ, 0 < p ∧ ∃ k₀ b : ℕ, ∀ k : ℕ, k₀ < k →
    c n (k + p) = c n k * n ^ b := by
  sorry

end OMA.S_oeis_a278743
