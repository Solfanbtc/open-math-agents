import Mathlib

/-!
# A240130: Least prime of the form prime(n)^2 + k^2, or 0 if none.

Source: https://oeis.org/A240130
Credit: @Solfanbtc

`a(n)` (offset 1) is the least prime of the form `prime(n)^2 + k^2` (`k` an integer; `k = 0`
gives `prime(n)^2`, which is not prime), or 0 if there is none. Data: 5, 13, 29, 53, 137, 173,
293, 397, 593, 857, 977, 1373, 1697, 1913, 2213, 2909, 3517. Since `sInf ∅ = 0` in `ℕ`, the
definition below gives exactly "the least such prime, or 0 if none".

Question (J. Sondow, OEIS A240130, checked for `n ≤ 10^6`): "Is a(n) < a(n+1) for all n?"
We state the affirmative answer: `a(n) < a(n+1)` for every `n ≥ 1`.
(This implies `a(n) > 0` for all `n`, the conjecture stated separately in `oeis-a240131`, but is
strictly stronger, so it is not a duplicate.) Python3 confirms the data and the strict increase
for `n ≤ 2000`.

`prime(n)` (1-indexed) is `Nat.nth Nat.Prime (n - 1)`.
-/

namespace OMA.S_oeis_a240130

/-- `prime n`, the n-th prime with `prime 1 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A240130(n): the least prime `prime(n)^2 + k^2`, or 0 if none. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {q : ℕ | q.Prime ∧ ∃ k : ℕ, q = prime n ^ 2 + k ^ 2}

/-- Sondow's question, answered affirmatively: A240130 is strictly increasing. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n < a (n + 1) := by
  sorry

end OMA.S_oeis_a240130
