import Mathlib

/-!
# A372409: Determinant of the matrix obtained from [Jacobi(i-j, 2*n+1)]_{0<i,j<n} by replacing all the entries in the first row by 1, where Jacobi(a,m) denotes the Jacobi symbol (a/m).

Source: https://oeis.org/A372409
Credit: @Solfanbtc

Claim (entry comment, Conjecture 1, Zhi-Wei Sun): if p = 2n + 1 is prime (n > 1), then
a(n) / ⌊(p-2)/3⌋ equals (-1)^((p+3)/4) if p ≡ 1 (mod 4), and (-1)^((h(-p)+1)/2) if
p ≡ 3 (mod 4), where h(-p) is the class number of ℚ(√-p). Stated as
a(n) = sign · ⌊(p-2)/3⌋ with that sign.

Only Conjecture 1 is stated. The entry's Conjecture 2 (det S(p) = -det T(p) = 2^((p-5)/2)·s(p))
is false as literally written. At p = 5, S = [1] has determinant 1 = 2^0·s(5), but
T = [[1, 1], [1, -1]] (indices 0..1, first row replaced by 1) has determinant -2, so
det S ≠ -det T. A python check finds det T = -2·det S for every prime 5 ≤ p < 200, which suggests
a typo in the T part. Conjecture 1 is a separate numbered claim.

Conventions. The matrix is indexed by 1 ≤ i, j ≤ n - 1 (size n - 1), with entries
jacobiSym (i - j) (2n + 1), and its first row (i = 1) replaced by 1's. h(-p) is
`NumberField.classNumber` of ℚ[X]/(X² + p) ≅ ℚ(√-p); the statement quantifies over the (true)
irreducibility fact that makes this a field. A python check (h(-p) by counting reduced forms)
confirms the claim for all primes 5 ≤ p < 200, matching the entry's data (a(3) = -1, ...).
-/

namespace OMA.S_oeis_a372409

open Polynomial

/-- The matrix of A372409(n): Jacobi(i - j, 2n+1) for 1 ≤ i, j ≤ n - 1, first row all 1. -/
def M (n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℤ := fun i j =>
  if i.val = 0 then 1 else jacobiSym ((i.val : ℤ) - j.val) (2 * n + 1)

/-- A372409(n). -/
def a (n : ℕ) : ℤ := (M n).det

/-- Class number of ℚ(√-p) = ℚ[X]/(X² + p). -/
noncomputable def h (p : ℕ) [Fact (Irreducible (X ^ 2 + C (p : ℚ)))] : ℕ :=
  NumberField.classNumber (AdjoinRoot (X ^ 2 + C (p : ℚ)))

theorem main : ∀ n : ℕ, 1 < n → (2 * n + 1).Prime →
    ∀ _ : Fact (Irreducible (X ^ 2 + C ((2 * n + 1 : ℕ) : ℚ))),
      a n = (if (2 * n + 1) % 4 = 1 then (-1 : ℤ) ^ ((2 * n + 1 + 3) / 4)
              else (-1 : ℤ) ^ ((h (2 * n + 1) + 1) / 2)) * ((2 * n + 1 - 2) / 3 : ℕ) := by
  sorry

end OMA.S_oeis_a372409
