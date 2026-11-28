import Mathlib

/-!
# A111339: Conjectured to be the numbers that do not appear in A006509.

Source: https://oeis.org/A111339
Credit: @Solfanbtc

Cald's sequence A006509: `c(1) = 1`. Then `c(n+1) = c(n) - prime(n)` if that value is positive
and new (not among `c(1), ..., c(n)`). Otherwise `c(n+1) = c(n) + prime(n)` if that is new.
Otherwise `c(n+1) = 0`. Data: 1, 3, 6, 11, 4, 15, 2, 19, 38, ...

A111339 is conjectured to be the set of numbers that never appear in A006509; N. J. A. Sloane
notes that there is no known proof that any of these terms is missing. Stated here: none of the
listed terms of A111339 (5, 7, 8, 9, 10, 13, ..., 109) ever occurs in A006509. In Python, the
first `2·10^5` terms of A006509 contain every number below 110 except exactly these, and
R. C. Lyons checked that 5 is absent from the first `10^8` terms.

In Lean, `prime(n) = Nat.nth Nat.Prime (n - 1)`, and `terms k = [c(k+1), ..., c(1)]` is built
step by step, so newness is membership in the list built so far.
-/

namespace OMA.S_oeis_a111339

/-- `terms k = [c(k+1), ..., c(1)]` for A006509, most recent first. -/
noncomputable def terms : ℕ → List ℤ
  | 0 => [1]
  | k + 1 =>
    let l := terms k
    let c := l.headD 0
    let p : ℤ := Nat.nth Nat.Prime k
    (if 0 < c - p ∧ c - p ∉ l then c - p else if c + p ∉ l then c + p else 0) :: l

/-- A006509(n) for `n ≥ 1`. -/
noncomputable def c (n : ℕ) : ℤ := (terms (n - 1)).headD 0

/-- The listed terms of A111339. -/
def data : List ℤ :=
  [5, 7, 8, 9, 10, 13, 14, 17, 20, 21, 22, 23, 25, 27, 28, 30, 31, 33, 37, 39, 40, 41, 42, 43,
    45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 57, 58, 59, 60, 64, 65, 66, 69, 72, 74, 75, 78, 79,
    82, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 99, 101, 102, 103, 104, 105, 107, 108, 109]

theorem main : ∀ x ∈ data, ∀ n : ℕ, 1 ≤ n → c n ≠ x := by
  sorry

end OMA.S_oeis_a111339
