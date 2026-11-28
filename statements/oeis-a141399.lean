import Mathlib

/-!
# A141399: Positive integers k such that the distinct primes that divide k or k+1 form a set of consecutive primes.

Source: https://oeis.org/A141399
Credit: @Solfanbtc

With `p(r)` the `r`-th prime and `P(r) = p(1) ⋯ p(r)` (A002110):
* A118478(r) is the least positive integer `k` with `P(r) ∣ k (k+1)`;
* A002072(r) is the largest integer `k ≥ 1` such that both `k` and `k + 1` are `p(r)`-smooth
  (no prime factor greater than `p(r)`); the set of such `k` is finite by Størmer's theorem.
A term `k` of A141399 with `ω(k(k+1)) = r` satisfies `rad(k(k+1)) = P(r)`, hence lies in
`[A118478(r), A002072(r)]`.

Conjecture (K. Clements, 2026, in the entry): A118478(r) > A002072(r) for every `r > 13` (with
the entry's exhaustive search for smaller `r`, this would imply that A141399 has no terms beyond
the 28 known ones). python3: the definitions reproduce A118478(1..8) = 1, 2, 5, 14, 209, 714,
714, 62985 and A002072(1..6) = 1, 8, 80, 4374, 9800, 123200 from the entry's table.
-/

namespace OMA.S_oeis_a141399

/-- `p(r)`, the `r`-th prime (`r ≥ 1`). -/
noncomputable def p (r : ℕ) : ℕ := Nat.nth Nat.Prime (r - 1)

/-- `P(r) = p(1) ⋯ p(r)`. -/
noncomputable def P (r : ℕ) : ℕ := ∏ i ∈ Finset.Icc 1 r, p i

/-- `n` is `p(r)`-smooth. -/
def Smooth (r n : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ n → q ≤ Nat.nth Nat.Prime (r - 1)

/-- A118478(r). -/
noncomputable def A118478 (r : ℕ) : ℕ := sInf {k : ℕ | 1 ≤ k ∧ P r ∣ k * (k + 1)}

/-- A002072(r). -/
noncomputable def A002072 (r : ℕ) : ℕ := sSup {k : ℕ | 1 ≤ k ∧ Smooth r k ∧ Smooth r (k + 1)}

/-- Clements's conjecture. -/
theorem main : ∀ r : ℕ, 13 < r → A002072 r < A118478 r := by
  sorry

end OMA.S_oeis_a141399
