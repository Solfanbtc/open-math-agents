import Mathlib

/-!
# A179481: a(n) = 2*t(n)-1 where t(n) is the sequence of records positions of A179480.

Source: https://oeis.org/A179481
Credit: @Solfanbtc

A179480 (offset 2): for odd `m > k > 0` write `m ↔ k` for the odd part of `m - k` (A000265). The
sequence `m ↔ 1, m ↔ (m ↔ 1), ...` is periodic, and A179480(n) is its smallest period for
`m = 2n - 1`: 1, 1, 2, 1, 3, 3, 2, 1, 5, ... A179481 lists `2t - 1` for the record positions `t` of
A179480 (positions `t ≥ 2` where the value exceeds all earlier values): 3, 7, 11, 19, 23, 29, ...

Question (V. Shevelev, OEIS A179481; G. W. Adamson conjectures yes via the coach theorem):
"Is every term of this sequence prime?" We state the affirmative answer: `2t - 1` is prime for every
record position `t` of A179480.
Python3: these definitions reproduce the listed terms of A179480 and A179481, and all 430 record
terms with `t < 3000` are prime.
-/

namespace OMA.S_oeis_a179481

/-- The odd part of `x` (A000265; `oddPart 0 = 0`). -/
def oddPart (x : ℕ) : ℕ := x / 2 ^ x.factorization 2

/-- `x ↦ m ↔ x` for `m = 2n - 1`. -/
def f (n x : ℕ) : ℕ := oddPart (2 * n - 1 - x)

/-- A179480(n): the least period of `f n^[1] 1, f n^[2] 1, ...`. -/
noncomputable def A179480 (n : ℕ) : ℕ :=
  sInf {P | 0 < P ∧ ∀ j : ℕ, 1 ≤ j → (f n)^[j + P] 1 = (f n)^[j] 1}

/-- `t` is a record position of A179480. -/
def IsRecord (t : ℕ) : Prop := 2 ≤ t ∧ ∀ s : ℕ, 2 ≤ s → s < t → A179480 s < A179480 t

/-- Affirmative answer to Shevelev's question: every term of A179481 is prime. -/
theorem main : ∀ t : ℕ, IsRecord t → (2 * t - 1).Prime := by
  sorry

end OMA.S_oeis_a179481
