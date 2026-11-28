import OMAStatements.S_oeis_a089637
import Mathlib

namespace OMA.A089637
open OMA.S_oeis_a089637

/-- If the twin primes were bounded by `B`, then between consecutive twin pairs there would be at
most `B` primes, so the value `B + 1` would never occur. -/
theorem result : type_of% @OMA.S_oeis_a089637.main := by
  intro hwd
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨B, hB⟩ := hfin.bddAbove
  obtain ⟨p, q, ⟨-, hq, -, -⟩, hcard⟩ := hwd (B + 1)
  have hqB : q ≤ B := hB hq
  have hle : ((Finset.Ioo (p + 2) q).filter Nat.Prime).card ≤ q :=
    (Finset.card_filter_le _ _).trans (by simp only [Nat.card_Ioo]; omega)
  omega

end OMA.A089637

theorem OMA.solution : type_of% @OMA.S_oeis_a089637.main := OMA.A089637.result
