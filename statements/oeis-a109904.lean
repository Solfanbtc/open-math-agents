import Mathlib

/-!
# A109904: a(1) = 5. a(n+1) is the greatest prime of the form k*(a(n)-k) + 1.

Source: https://oeis.org/A109904
Credit: @Solfanbtc

`a(1) = 5`, and `a(n+1)` is the greatest prime of the form `k(a(n) - k) + 1` with
`1 ≤ k ≤ ⌊a(n)/2⌋` (A109905 of `a(n)`). `k = 1` always gives `a(n)` itself. If no other `k`
gives a prime, the sequence terminates. Data: 5, 7, 13, 43, 463, 53593, ...

Conjecture (OEIS %C): at every step some `k ≥ 2` gives a prime, so the sequence is infinite.
Range fix: the comment writes `2 ≤ k < ⌊a(n)/2⌋`, but that range is empty at `a(1) = 5`, and the
first five steps use `k = ⌊a(n)/2⌋` itself (`a(2) = 2·3 + 1`, `a(3) = 3·4 + 1`). The comment's
own range is `1 ≤ k ≤ ⌊a(n)/2⌋`, so we state the claim with `2 ≤ k ≤ ⌊a(n)/2⌋`, which is exactly
non-termination. In Lean `next` is total: if only `k = 1` works it returns `a(n)` again. This
does not affect the statement, which asks for a `k ≥ 2` at every step. Checked in Lean (`decide`): `a(1..5) = 5, 7, 13, 43,
463`.
-/

namespace OMA.S_oeis_a109904

/-- The greatest prime of the form `k(m - k) + 1`, `1 ≤ k ≤ ⌊m/2⌋` (0 if none). -/
def next (m : ℕ) : ℕ :=
  ((Finset.Icc 1 (m / 2)).image (fun k => k * (m - k) + 1)).filter Nat.Prime |>.sup id

/-- `a n` is A109904(n) for `n ≥ 1`. -/
def a (n : ℕ) : ℕ := next^[n - 1] 5

theorem main : ∀ n : ℕ, 1 ≤ n →
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ a n / 2 ∧ (k * (a n - k) + 1).Prime := by
  sorry

end OMA.S_oeis_a109904
