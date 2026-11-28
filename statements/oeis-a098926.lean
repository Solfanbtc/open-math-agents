import Mathlib

/-!
# A098926: Permanent of the (0,1)-matrix with ij-th entry equal to zero iff (i=1,j=1),(i=1,j=2),(i=1,j=3),(i=2,j=3),(i=3,j=3),... In other words, the ij-th entry of the matrix is zero iff it is on the path which start from the entry (i=1,j=1) and moves in the matrix alternating 3 steps to the right to 3 steps down.

Source: https://oeis.org/A098926
Credit: @Solfanbtc

`a(n)` (offset 0) is the permanent of the `n × n` (0,1)-matrix whose entry `(i, j)`
(1-indexed) is `0` exactly on the path `(1,1),(1,2),(1,3),(2,3),(3,3),(3,4),(3,5),(4,5),…`,
i.e. iff `j = i + 1`, or `i` is odd and `j ∈ {i, i + 2}` (Andrew Howroyd's PARI program:
entry `1` iff `j - i ≠ 1` and (`i` even or `|j - i - 1| ≠ 1`)). `a(0) = 1` (empty permanent).

Conjecture (Manuel Kauers and Christoph Koutschan, Mar 02 2023, arXiv:2303.02793): the
order-8, degree-7 recurrence below holds for all `n ≥ 0`. (The entry also gives an equivalent
conjectured differential equation for the g.f., and V. Kotesovec's asymptotic `a(n) ~ e^{-2} n!`
derived from it; those are not stated here. M. Alekseyev notes, Jun 2025, that the formulas
`a(n) = A002464(n)` for even `n` and `a(n) = A002464(n) - A002464(n-1)` for odd `n` allow one
to verify the conjectures.)
Checked with python3: the recurrence holds on all 25 listed terms, i.e. for `0 ≤ n ≤ 16`.
-/

namespace OMA.S_oeis_a098926

/-- The `n × n` (0,1)-matrix of A098926 (indices shifted to be 1-based). -/
def M (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j =>
  if (j.val + 1 = i.val + 1 + 1) ∨
      ((i.val + 1) % 2 = 1 ∧ (j.val + 1 = i.val + 1 ∨ j.val + 1 = i.val + 1 + 2))
  then 0 else 1

/-- A098926. -/
def a (n : ℕ) : ℤ := (M n).permanent

/-- The Kauers–Koutschan recurrence. -/
theorem main : ∀ n : ℕ,
    let m : ℤ := n
    (3*m^5 + 80*m^4 + 763*m^3 + 3184*m^2 + 5915*m + 4080) * a (n+8)
    + (-3*m^5 - 83*m^4 - 833*m^3 - 3663*m^2 - 6967*m - 4465) * a (n+7)
    + (-3*m^7 - 122*m^6 - 2039*m^5 - 18038*m^4 - 90333*m^3 - 252920*m^2 - 364438*m - 211080)
        * a (n+6)
    + (17*m^5 + 445*m^4 + 4253*m^3 + 17161*m^2 + 24893*m + 1765) * a (n+5)
    + (9*m^7 + 318*m^6 + 4409*m^5 + 30672*m^4 + 113879*m^3 + 219268*m^2 + 186788*m + 35600)
        * a (n+4)
    + (-m^5 + 103*m^4 + 2125*m^3 + 14395*m^2 + 38283*m + 32845) * a (n+3)
    + (-9*m^7 - 294*m^6 - 3677*m^5 - 22722*m^4 - 76591*m^3 - 146304*m^2 - 157554*m - 81720)
        * a (n+2)
    - (m+1) * (13*m^4 + 388*m^3 + 3717*m^2 + 13424*m + 16865) * a (n+1)
    + m * (m+1) * (3*m^5 + 95*m^4 + 1113*m^3 + 5983*m^2 + 14907*m + 14025) * a n = 0 := by
  sorry

end OMA.S_oeis_a098926
