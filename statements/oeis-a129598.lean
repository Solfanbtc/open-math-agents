import Mathlib

/-!
# A129598: a(n) = n * A111089(n).

Source: https://oeis.org/A129598
Credit: @Solfanbtc

`a(n) = n · P(2n)` (offset 1), `P` the largest prime factor (A111089(n) = largest prime factor of
`2n`): 2, 4, 9, 8, 25, 18, ... A050399(n) is the least `k` with `gcd(φ(k), k) = n`:
1, 4, 9, 8, 25, 18, 49, ... (python3 reproduces both data lists).

The entry states two conjectures:
1. `a` differs from A050399 exactly at the positions in A089966;
2. for all `n > 1`, `a(n)` divides A050399(n).

Conjecture 1 is contradicted by the entry's own example: `a(30) = 150 ≠ 450 = A050399(30)`, but
30 is not in A089966 (`ω(30) = 3`, while `gpf(30) mod lpf(30) = 5 mod 2 = 1`); python3 finds
further such `n` (60, 65, 66, 70, 77, ...). Only conjecture 2 is stated here (python3: true for
`2 ≤ n ≤ 400`).
-/

namespace OMA.S_oeis_a129598

/-- The largest prime factor of `m` (0 for `m ≤ 1`). -/
def gpf (m : ℕ) : ℕ := m.primeFactors.sup id

/-- A129598(n) = n · gpf(2n). -/
def a (n : ℕ) : ℕ := n * gpf (2 * n)

/-- A050399(n): the least `k ≥ 1` with `gcd(φ(k), k) = n`. -/
noncomputable def A050399 (n : ℕ) : ℕ := sInf {k : ℕ | 1 ≤ k ∧ Nat.gcd (Nat.totient k) k = n}

/-- Conjecture 2: `a(n)` divides A050399(n) for `n > 1`. -/
theorem main : ∀ n : ℕ, 1 < n → a n ∣ A050399 n := by
  sorry

end OMA.S_oeis_a129598
