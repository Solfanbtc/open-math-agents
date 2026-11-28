import OMAStatements.S_oeis_a128381
import Mathlib

/-!
Adamson conjectured that the k-fold binomial transform b_k of (τ(1), τ(2), ...) has a zero term
only for k = 6 and k = 24. Since τ(1) = 1, τ(2) = -24, τ(3) = 252, the second term is
b_k(2) = k^2 - 48k + 252 = (k - 6)(k - 42), so k = 42 also gives a zero term.
-/

namespace OMA.A128381
open Polynomial OMA.S_oeis_a128381

/-- The coefficients of `(1 - X ^ m) ^ N`. -/
lemma coeff_one_sub_X_pow_pow (m N k : ℕ) (hm : 0 < m) :
    ((1 - X ^ m : ℤ[X]) ^ N).coeff k =
      if m ∣ k then (-1) ^ (k / m) * (N.choose (k / m) : ℤ) else 0 := by
  have h : (1 - X ^ m : ℤ[X]) ^ N =
      ∑ i ∈ Finset.range (N + 1), C ((-1) ^ i * (N.choose i : ℤ)) * X ^ (m * i) := by
    rw [sub_eq_neg_add, add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_pow, mul_one, neg_pow, ← pow_mul, C_mul, C_pow, C_neg, C_1]
    simp only [map_natCast]
    ring
  rw [h, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    rw [Nat.mul_div_cancel_left q hm]
    by_cases hq : q < N + 1
    · rw [Finset.sum_eq_single q]
      · simp
      · intro i _ hi
        rw [if_neg]
        intro h'
        exact hi (Nat.eq_of_mul_eq_mul_left hm h'.symm)
      · intro h'; exact absurd (Finset.mem_range.2 hq) h'
    · rw [Finset.sum_eq_zero]
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      · intro i hi
        rw [if_neg]
        intro h'
        have := Nat.eq_of_mul_eq_mul_left hm h'
        simp at hi; omega
  · rw [Finset.sum_eq_zero]
    intro i _
    rw [if_neg]
    rintro rfl
    exact hdvd (dvd_mul_right m i)

/-- The case `m = 1`, which `simp` writes `1 - X`. -/
lemma coeff_one_sub_X_pow (N k : ℕ) :
    ((1 - X : ℤ[X]) ^ N).coeff k = (-1) ^ k * (N.choose k : ℤ) := by
  simpa using coeff_one_sub_X_pow_pow 1 N k one_pos

lemma tau_one : τ 1 = 1 := by
  simp [τ, coeff_X_mul, coeff_one_sub_X_pow]

lemma tau_two : τ 2 = -24 := by
  rw [τ, coeff_X_mul]
  simp only [show Finset.Icc 1 2 = {1, 2} from rfl, Finset.prod_insert (by decide : (1:ℕ) ∉ ({2} : Finset ℕ)),
    Finset.prod_singleton]
  rw [coeff_mul]
  simp [Finset.Nat.antidiagonal_succ, coeff_one_sub_X_pow_pow, coeff_one_sub_X_pow]

lemma tau_three : τ 3 = 252 := by
  rw [τ, coeff_X_mul]
  simp only [show Finset.Icc 1 3 = {1, 2, 3} from rfl,
    Finset.prod_insert (by decide : (1:ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.prod_insert (by decide : (2:ℕ) ∉ ({3} : Finset ℕ)), Finset.prod_singleton]
  rw [← mul_assoc, coeff_mul]
  simp [Finset.Nat.antidiagonal_succ, coeff_mul, coeff_one_sub_X_pow_pow, coeff_one_sub_X_pow]
  decide

theorem result : ¬ (type_of% @OMA.S_oeis_a128381.main) := by
  intro h
  have h42 : b 42 2 = 0 := by
    simp [b, Finset.sum_range_succ, tau_one, tau_two, tau_three]
  have := (h 42 (by norm_num)).1 ⟨2, h42⟩
  omega

end OMA.A128381

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a128381.main) := OMA.A128381.result
