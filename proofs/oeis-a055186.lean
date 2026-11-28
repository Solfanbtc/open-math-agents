import OMAStatements.S_oeis_a055186
import Mathlib

/-!
Cloitre conjectured a(n) < 2√n for the cumulative counting sequence A055186. For the sequence as
now defined, a(698) = 53, while 2√698 < 53 since 4 · 698 = 2792 < 2809 = 53^2.
-/

namespace OMA.A055186
open OMA.S_oeis_a055186

/-- The lists only grow. -/
lemma length_mono (k : ℕ) : ∀ j, (seqAfter k).length ≤ (seqAfter (k + j)).length := by
  intro j
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    refine ih.trans ?_
    show (seqAfter (k + j)).length ≤ (seqAfter (k + j) ++ segment (seqAfter (k + j))).length
    simp

/-- Each list is a prefix of the next, so a term, once written, never changes. -/
lemma getD_stable (k i : ℕ) (hi : i < (seqAfter k).length) :
    ∀ j, (seqAfter (k + j)).getD i 0 = (seqAfter k).getD i 0 := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    have hlen : i < (seqAfter (k + j)).length := lt_of_lt_of_le hi (length_mono k j)
    rw [← ih]
    show (seqAfter (k + j) ++ segment (seqAfter (k + j))).getD i 0 = _
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]

set_option maxRecDepth 100000 in
lemma a_698 : a 698 = 53 := by
  have h := getD_stable 20 697 (by decide) 678
  show (seqAfter (20 + 678)).getD 697 0 = 53
  rw [h]
  decide

/-- `a(698) = 53 > 2 √698`, since `53 ^ 2 = 2809 > 2792 = 4 · 698`. -/
theorem result : ¬ (type_of% @OMA.S_oeis_a055186.main) := by
  rintro ⟨h, -⟩
  have h1 := h 698 (by norm_num)
  rw [a_698] at h1
  have hs : Real.sqrt 698 < 53 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  push_cast at h1
  linarith

end OMA.A055186

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a055186.main) := OMA.A055186.result
