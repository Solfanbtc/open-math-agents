import OMAStatements.S_oeis_a128392
import Mathlib

/-!
Adamson conjectured that among the Dirichlet products id^{*k} * τ (k ≥ 1) only k = 12 has a zero
term. At a prime p the product is τ(p) + k p, and τ(7) = -16744 = -2392 · 7, so k = 2392 gives
a zero at n = 7.
-/

namespace OMA.A128392
open Polynomial ArithmeticFunction OMA.S_oeis_a128392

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

lemma coeff_one_sub_X_pow (N k : ℕ) :
    ((1 - X : ℤ[X]) ^ N).coeff k = (-1) ^ k * (N.choose k : ℤ) := by
  simpa using coeff_one_sub_X_pow_pow 1 N k one_pos

lemma tau_one : tau 1 = 1 := by
  simp [tau, coeff_one_sub_X_pow]

lemma tau_seven : tau 7 = -16744 := by
  rw [tau, if_neg (by norm_num)]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  simp [coeff_mul, Finset.Nat.antidiagonal_succ, coeff_one_sub_X_pow_pow, coeff_one_sub_X_pow]
  decide

/-- The divisor pairs of a prime. -/
lemma antidiag_prime (p : ℕ) (hp : p.Prime) : p.divisorsAntidiagonal = {(1, p), (p, 1)} := by
  ext ⟨a, b⟩
  simp only [Nat.mem_divisorsAntidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨h, -⟩
    have hd : a ∣ p := ⟨b, h.symm⟩
    rcases (Nat.dvd_prime hp).1 hd with rfl | rfl
    · left; exact ⟨rfl, by simpa using h⟩
    · right; exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hp.pos (h.trans (mul_one _).symm)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [hp.ne_zero]

/-- `(id^k)(1) = 1` and `(id^k)(p) = k p` for a prime `p`. -/
lemma idpow_one (k : ℕ) :
    (((ArithmeticFunction.id : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) ^ k) 1 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_apply, Nat.divisorsAntidiagonal_one]; simp [ih]

lemma idpow_prime (k p : ℕ) (hp : p.Prime) :
    (((ArithmeticFunction.id : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) ^ k) p = k * p := by
  induction k with
  | zero => simp [hp.one_lt.ne']
  | succ k ih =>
    rw [pow_succ, mul_apply, antidiag_prime p hp]
    rw [Finset.sum_pair (by simp [hp.one_lt.ne'])]
    simp [ih, idpow_one]
    ring

theorem result : ¬ (type_of% @OMA.S_oeis_a128392.main) := by
  intro h
  have h7 : f 2392 7 = 0 := by
    rw [f, mul_apply, antidiag_prime 7 (by norm_num),
      Finset.sum_pair (by norm_num)]
    simp only [idpow_one, idpow_prime 2392 7 (by norm_num)]
    change 1 * tau 7 + (2392 * 7 : ℤ) * tau 1 = 0
    rw [tau_seven, tau_one]; norm_num
  have := (h 2392 (by norm_num)).1 ⟨7, by norm_num, h7⟩
  omega

end OMA.A128392

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a128392.main) := OMA.A128392.result
