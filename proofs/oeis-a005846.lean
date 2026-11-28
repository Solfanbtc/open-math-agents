import OMAStatements.S_oeis_a005846
import Mathlib

/-!
The set H = {n^2 + n : n ≤ A} is admissible (n ↦ n(n+1) misses a residue class modulo every prime p,
since it takes the value 0 at both 0 and -1), so the prime k-tuples conjecture gives m with every
m + n^2 + n prime; B = m works.
-/

namespace OMA.A005846
open OMA.S_oeis_a005846

/-- The values `n^2 + n` miss a residue class modulo every prime: `x ↦ x (x + 1)` on `ZMod p`
takes the same value at `0` and `-1`, so it is not injective, hence not surjective. -/
lemma admissible (A : ℕ) : Admissible ((Finset.range (A + 1)).image fun n => n ^ 2 + n) := by
  intro p hp
  have := Fact.mk hp
  let g : ZMod p → ZMod p := fun x => x * (x + 1)
  have hni : ¬ Function.Injective g := by
    intro hinj
    have h0 : g 0 = g (-1) := by simp [g]
    have h := congrArg (· + 1) (hinj h0)
    simp at h
  have hns : ¬ Function.Surjective g := fun hs => hni (Finite.injective_iff_surjective.2 hs)
  simp only [Function.Surjective, not_forall, not_exists] at hns
  obtain ⟨c, hc⟩ := hns
  refine ⟨(-c).val, ZMod.val_lt _, ?_⟩
  intro h hh hdvd
  simp only [Finset.mem_image, Finset.mem_range] at hh
  obtain ⟨n, -, rfl⟩ := hh
  have hz := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
  push_cast at hz
  rw [ZMod.natCast_zmod_val] at hz
  apply hc n
  simp only [g]
  linear_combination hz

theorem result : type_of% @OMA.S_oeis_a005846.main := by
  intro hk A
  obtain ⟨m, -, hm⟩ := hk _ (admissible A) 0
  refine ⟨m, fun n hn => ?_⟩
  have := hm (n ^ 2 + n) (Finset.mem_image.2 ⟨n, Finset.mem_range.2 (by omega), rfl⟩)
  rwa [add_comm] at this

end OMA.A005846

theorem OMA.solution : type_of% @OMA.S_oeis_a005846.main := OMA.A005846.result
