import Mathlib

/-!
# A181280: Number of 4Xn binary matrices M with rows in strictly increasing order and rows of M*Mtranspose (mod 2) in strictly decreasing ord

Source: https://oeis.org/A181280
Credit: @Solfanbtc

`a(n)` (offset 1) counts the `4 × n` binary matrices `M` whose rows, read as binary numbers (first
column most significant), are strictly increasing, and whose Gram matrix `M Mᵀ (mod 2)` has rows,
read the same way, strictly decreasing. (The entry's 4×5 example satisfies exactly these
conventions.) Data: 0, 0, 0, 58, 1629, 28924, 507052, ... (python3 brute force with this
definition reproduces `n ≤ 6`).

Conjecture (M. Kauers and C. Koutschan, Mar 02 2023, OEIS A181280):
`a(n) = (1/3) 2^(2n-11) (6n^2 - 219n + 820) - (1/9) 2^(n-5) (3n + 32) - (113/3) (-1)^n 2^(3n-14)
 + 2^(4n-9) - (1/3) (-1)^n 2^(2n-11) (13n - 164) + (1/9) 2^(3n-14) (288n - 3473)`.
Minimal range fix: the formula fails for `n = 1, 2, 3` (where `a(n) = 0`) and matches all 15 listed
terms with `4 ≤ n ≤ 18` (python3, exact rationals), so we state it for `n ≥ 4`. Powers of 2 with
possibly negative exponent are integer powers (`zpow`) in `ℚ`.
-/

namespace OMA.S_oeis_a181280

/-- Row `i` of `M` as a binary number (column 0 most significant). -/
def rowVal {n : ℕ} (M : Fin 4 → Fin n → Bool) (i : Fin 4) : ℕ :=
  ∑ j : Fin n, if M i j then 2 ^ (n - 1 - j) else 0

/-- Row `i` of `M Mᵀ (mod 2)` as a binary number (column 0 most significant). -/
def gramVal {n : ℕ} (M : Fin 4 → Fin n → Bool) (i : Fin 4) : ℕ :=
  ∑ j : Fin 4, if (∑ k : Fin n, if M i k && M j k then 1 else 0) % 2 = 1 then 2 ^ (3 - (j : ℕ)) else 0

/-- A181280(n). -/
def a (n : ℕ) : ℕ :=
  Fintype.card {M : Fin 4 → Fin n → Bool //
    ∀ i j : Fin 4, i < j → rowVal M i < rowVal M j ∧ gramVal M j < gramVal M i}

/-- Kauers–Koutschan's closed form, for `n ≥ 4`. -/
theorem main : ∀ n : ℕ, 4 ≤ n →
    (a n : ℚ) = 1 / 3 * (2 : ℚ) ^ (2 * (n : ℤ) - 11) * (6 * n ^ 2 - 219 * n + 820)
      - 1 / 9 * (2 : ℚ) ^ ((n : ℤ) - 5) * (3 * n + 32)
      - 113 / 3 * (-1) ^ n * (2 : ℚ) ^ (3 * (n : ℤ) - 14)
      + (2 : ℚ) ^ (4 * (n : ℤ) - 9)
      - 1 / 3 * (-1) ^ n * (2 : ℚ) ^ (2 * (n : ℤ) - 11) * (13 * n - 164)
      + 1 / 9 * (2 : ℚ) ^ (3 * (n : ℤ) - 14) * (288 * n - 3473) := by
  sorry

end OMA.S_oeis_a181280
