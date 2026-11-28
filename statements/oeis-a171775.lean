import Mathlib

/-!
# A171775: a(n) = smallest number M such that there exist bases b_2, b_3, ..., b_n with the property that M written in base b_k is a k-digit palindrome for all k=2..n.

Source: https://oeis.org/A171775
Credit: @Solfanbtc

Claim (entry formula, conjectured by Max Alekseyev, 2026): a(n) = 2^((n-1)(n-2)) for n ≥ 7.
(The entry records the cases n = 7, 8 and, by computation of Jeff Sponaugle, n = 10, 11; the
listed terms give a(7) = 2^30, a(8) = 2^42, a(9) = 2^56. The general claim is stated.)

Conventions: a k-digit palindrome in base b ≥ 2 means that the base-b digit list of M
(`Nat.digits b M`, no leading zeros) has length k and reads the same reversed. M is a positive
integer. "Smallest number" is stated as `IsLeast`: 2^((n-1)(n-2)) has the property, and every M
with the property is at least that.
-/

namespace OMA.S_oeis_a171775

/-- M is a k-digit palindrome in some base b ≥ 2. -/
def IsPal (k M : ℕ) : Prop :=
  ∃ b : ℕ, 2 ≤ b ∧ (Nat.digits b M).length = k ∧ (Nat.digits b M).reverse = Nat.digits b M

/-- M is a k-digit palindrome in some base for every k = 2..n. -/
def Good (n M : ℕ) : Prop := 0 < M ∧ ∀ k : ℕ, 2 ≤ k → k ≤ n → IsPal k M

theorem main : ∀ n : ℕ, 7 ≤ n → IsLeast {M : ℕ | Good n M} (2 ^ ((n - 1) * (n - 2))) := by
  sorry

end OMA.S_oeis_a171775
