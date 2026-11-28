import Mathlib

/-!
# A330547: a(1)=2; thereafter a(n) = a(n-1) + (-1)^(n+1)*(prime(n)-prime(n-1)) (where prime(k) denotes the k-th prime).

Source: https://oeis.org/A330547
Credit: @Solfanbtc

`a(1) = 2` and `a(n) = a(n-1) + (-1)^(n+1) (prime(n) - prime(n-1))` for `n ≥ 2`, where `prime(k)` is
the k-th prime (`prime(1) = 2`, i.e. `Nat.nth Nat.Prime (k - 1)`). Data: 2, 1, 3, 1, 5, 3, 7, 5,
9, 3, 5, -1, ... (python3 reproduces all 86 listed terms). We index the recursion by `m = n - 1`.

Conjecture (M. Farrokhi D. G., Nov 12 2023, OEIS A330547): for an integer `k` let `X_k` be the set
of all `n` (`n ≥ 1`) with `(-1)^n a(n) = 2k - 1`. If `a, b` are integers with `a ≠ 0`, then `X_k`
contains infinitely many terms of the arithmetic progression `{a m + b : m ∈ ℤ}`.
-/

namespace OMA.S_oeis_a330547

/-- `prime k`, the k-th prime (`prime 1 = 2`). -/
noncomputable def prime (k : ℕ) : ℤ := Nat.nth Nat.Prime (k - 1)

/-- `s m = A330547(m + 1)`. -/
noncomputable def s : ℕ → ℤ
  | 0 => 2
  | m + 1 => s m + (-1) ^ (m + 3) * (prime (m + 2) - prime (m + 1))

/-- A330547(n), `n ≥ 1`. -/
noncomputable def A (n : ℕ) : ℤ := s (n - 1)

/-- Farrokhi's conjecture: each `X_k` meets every nonconstant arithmetic progression infinitely
often. -/
theorem main : ∀ k a b : ℤ, a ≠ 0 →
    {n : ℕ | 1 ≤ n ∧ (-1) ^ n * A n = 2 * k - 1 ∧ ∃ m : ℤ, (n : ℤ) = a * m + b}.Infinite := by
  sorry

end OMA.S_oeis_a330547
