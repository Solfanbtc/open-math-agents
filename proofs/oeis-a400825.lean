import OMAStatements.S_oeis_a400825
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! OEIS A400825: a Pocklington-type test. Write `2 ^ k = u + 1`, so
`N = 16 u (u + 1) + 1` and `(N - 1) / 4 = (2 ^ k - 1) 2 ^ (k + 2)`. If `N` were composite, its
least prime factor `q` would satisfy `q ^ 2 ≤ N`. In `ZMod q`, `y = 2 ^ (2 ^ k - 1)` has
`y ^ 2 ^ (k + 2) = -1 ≠ 1` (`q` is odd) and `y ^ 2 ^ (k + 3) = 1`, so `y` has order
`2 ^ (k + 3) = 8 (u + 1)`, which divides `q - 1`. Then `q ≥ 8 (u + 1) + 1` and
`q ^ 2 > 16 u (u + 1) + 1 = N`. -/

namespace OpenMath.A400825

open OMA.S_oeis_a400825

theorem main :
    ∀ k : ℕ, 1 ≤ k →
      (2 : ZMod (N k)) ^ ((N k - 1) / 4) = -1 → (N k).Prime := by
  intro k hk h
  obtain ⟨u, hu⟩ : ∃ u, 2 ^ k = u + 1 := ⟨2 ^ k - 1, by
    have := Nat.one_le_two_pow (n := k)
    omega⟩
  have hu1 : 1 ≤ u := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  have hN : N k = 16 * (u * (u + 1)) + 1 := by
    unfold N
    rw [pow_add, hu, Nat.add_sub_cancel]
    ring
  have hE : (N k - 1) / 4 = (2 ^ k - 1) * 2 ^ (k + 2) := by
    unfold N
    rw [Nat.add_sub_cancel,
      show (2 ^ k - 1) * 2 ^ (k + 4) = 4 * ((2 ^ k - 1) * 2 ^ (k + 2)) by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  by_contra hnp
  have hN2 : 2 ≤ N k := by
    rw [hN]
    nlinarith
  have hqp : (N k).minFac.Prime := Nat.minFac_prime (by omega)
  have hqdvd : (N k).minFac ∣ N k := Nat.minFac_dvd _
  have hsq : (N k).minFac ^ 2 ≤ N k := Nat.minFac_sq_le_self (by omega) hnp
  generalize (N k).minFac = q at hqp hqdvd hsq
  have hq2 : q ≠ 2 := by
    intro h2
    have : 2 ∣ N k := by
      rw [← h2]
      exact hqdvd
    rw [hN] at this
    omega
  haveI := Fact.mk hqp
  haveI : Fact (2 < q) := ⟨by
    have := hqp.two_le
    omega⟩
  have h' : ((2 : ZMod q) ^ (2 ^ k - 1)) ^ 2 ^ (k + 2) = -1 := by
    have h2 := congrArg (ZMod.castHom hqdvd (ZMod q)) h
    rw [hE, pow_mul, map_pow, map_pow, map_neg, map_one, map_ofNat] at h2
    exact h2
  generalize hy : (2 : ZMod q) ^ (2 ^ k - 1) = y at h'
  have hnot : ¬y ^ 2 ^ (k + 2) = 1 := by
    rw [h']
    exact ZMod.neg_one_ne_one
  have hfin : y ^ 2 ^ (k + 2 + 1) = 1 := by
    rw [pow_succ 2 (k + 2), pow_mul, h']
    norm_num
  have hord : orderOf y = 2 ^ (k + 2 + 1) := orderOf_eq_prime_pow hnot hfin
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.two_pow_pos _).ne'] at hfin
    exact zero_ne_one hfin
  have hdvd := ZMod.orderOf_dvd_card_sub_one hy0
  rw [hord] at hdvd
  have hle : 2 ^ (k + 2 + 1) ≤ q - 1 := Nat.le_of_dvd (by
    have := hqp.two_le
    omega) hdvd
  have h8 : 2 ^ (k + 2 + 1) = 8 * (u + 1) := by
    rw [pow_add, pow_add, hu]
    ring
  rw [h8] at hle
  have hsq' : (8 * (u + 1) + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega) 2
  rw [hN] at hsq
  nlinarith

end OpenMath.A400825

theorem OMA.solution : type_of% @OMA.S_oeis_a400825.main := OpenMath.A400825.main
