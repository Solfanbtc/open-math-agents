import OMAStatements.S_oeis_a000232
import Mathlib

/-!
Pawlik: if a(n) > 2 for every n ≥ 1, the Gilbreath conjecture holds. In every row n ≥ 1 the
entries after the first are even (row 1 holds differences of odd primes). If d n 0 = 1 and
d n 1 ≤ 2 (which a(n) ≥ 3 gives), then d n 1 ∈ {0, 2}, so d (n+1) 0 = |d n 1 - 1| = 1.
-/

namespace OMA.A000232
open OMA.S_oeis_a000232

/-- Every prime after the first is odd. -/
lemma nth_prime_odd (k : ℕ) (hk : 1 ≤ k) : Odd (Nat.nth Nat.Prime k) := by
  have hlt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime k :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  rw [Nat.nth_prime_zero_eq_two] at hlt
  exact (Nat.prime_nth_prime k).odd_of_ne_two (by omega)

/-- In every row `n ≥ 1`, the entries after the first are even. -/
lemma even_entry : ∀ n, 1 ≤ n → ∀ k, 1 ≤ k → Even (d n k) := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    intro k hk
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · show Even (Int.natAbs ((Nat.nth Nat.Prime (k + 1) : ℤ) - Nat.nth Nat.Prime k))
      obtain ⟨a, ha⟩ := nth_prime_odd (k + 1) (by omega)
      obtain ⟨b, hb⟩ := nth_prime_odd k hk
      rw [ha, hb, Int.natAbs_even]
      exact ⟨(a : ℤ) - b, by push_cast; ring⟩
    · show Even (Int.natAbs ((d n (k + 1) : ℤ) - d n k))
      obtain ⟨a, ha⟩ := ih (by omega) (k + 1) (by omega)
      obtain ⟨b, hb⟩ := ih (by omega) k hk
      rw [ha, hb, Int.natAbs_even]
      exact ⟨(a : ℤ) - b, by push_cast; ring⟩

theorem result : type_of% @OMA.S_oeis_a000232.main := by
  intro hyp n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · show Int.natAbs ((Nat.nth Nat.Prime 1 : ℤ) - Nat.nth Nat.Prime 0) = 1
      rw [Nat.nth_prime_one_eq_three, Nat.nth_prime_zero_eq_two]; rfl
    · have h0 : d n 0 = 1 := ih (by omega)
      obtain ⟨k, hk3, -, hle⟩ := hyp n (by omega)
      have h1 : d n 1 ≤ 2 := hle 1 (by omega)
      obtain ⟨a, ha⟩ := even_entry n (by omega) 1 le_rfl
      show Int.natAbs ((d n 1 : ℤ) - d n 0) = 1
      rw [h0]
      have : d n 1 = 0 ∨ d n 1 = 2 := by omega
      rcases this with h | h <;> rw [h] <;> rfl

end OMA.A000232

theorem OMA.solution : type_of% @OMA.S_oeis_a000232.main := OMA.A000232.result
