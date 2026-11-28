import Mathlib

/-!
# A114590: Number of peaks at even levels in all hill-free Dyck paths of semilength n+2 (a hill in a Dyck path is a peak at level 1).

Source: https://oeis.org/A114590
Credit: @Solfanbtc

A path of semilength `m` is encoded by the set `S ⊆ {0, ..., 2m-1}` of the positions of its up
steps (`#S = m`); its height after `j` steps is `2 #(S ∩ [0, j)) - j`, and it is a Dyck path
iff this height is `≥ 0` for all `j ≤ 2m`. A peak is a position `i` with `i ∈ S`, `i + 1 ∉ S`,
`i + 1 < 2m`; its level is the height after step `i`. A hill is a peak at level 1. `a(n)`
(offset 0) is the total number of peaks at even levels over all hill-free Dyck paths of
semilength `n + 2`: 1, 2, 8, 28, 103, ... (python3 brute force over all paths reproduces
`a(0..6)`; `#eval` of the definition below gives `a(0..4)`).

Conjecture (R. J. Mathar, 2012, in the entry): for `n ≥ 4`,
`2(n+2) a(n) + (-7n-9) a(n-1) - 18 a(n-2) + 2(-7n+19) a(n-3) + 4(-2n+3) a(n-4) = 0`.
python3 (with P. Barry's formula `a(n) = ∑_k ∑_j C(n-j, k-j) C(n-j, k) (j+1)`, which reproduces
the 25 listed terms): true for `4 ≤ n < 400`.
-/

namespace OMA.S_oeis_a114590

/-- The height after the first `j` steps: twice the number of up steps among them, minus `j`. -/
def height (S : Finset ℕ) (j : ℕ) : ℤ := 2 * ((S.filter (· < j)).card : ℤ) - j

/-- `S` encodes a Dyck path of semilength `m`. -/
abbrev IsDyck (m : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ Finset.range (2 * m) ∧ S.card = m ∧ ∀ j ≤ 2 * m, 0 ≤ height S j

/-- `i` is a peak of the path `S` of semilength `m`. -/
abbrev IsPeak (m : ℕ) (S : Finset ℕ) (i : ℕ) : Prop := i ∈ S ∧ i + 1 ∉ S ∧ i + 1 < 2 * m

/-- The number of peaks at even level of the path `S`. -/
def evenPeaks (m : ℕ) (S : Finset ℕ) : ℕ :=
  ((Finset.range (2 * m)).filter fun i => IsPeak m S i ∧ height S (i + 1) % 2 = 0).card

/-- `S` has no hill (no peak at level 1). -/
abbrev HillFree (m : ℕ) (S : Finset ℕ) : Prop :=
  ∀ i < 2 * m, IsPeak m S i → height S (i + 1) ≠ 1

/-- A114590(n). -/
def a (n : ℕ) : ℤ :=
  ∑ S ∈ (Finset.range (2 * (n + 2))).powerset.filter (fun S => IsDyck (n + 2) S ∧ HillFree (n + 2) S),
    (evenPeaks (n + 2) S : ℤ)

/-- Mathar's conjectured recurrence. -/
theorem main : ∀ n : ℕ, 4 ≤ n →
    2 * ((n : ℤ) + 2) * a n + (-7 * (n : ℤ) - 9) * a (n - 1) - 18 * a (n - 2) +
      2 * (-7 * (n : ℤ) + 19) * a (n - 3) + 4 * (-2 * (n : ℤ) + 3) * a (n - 4) = 0 := by
  sorry

end OMA.S_oeis_a114590
