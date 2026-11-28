import OMAStatements.S_oeis_a087556
import Mathlib

/-!
The conjecture says that every n ≥ 2 not divisible by 3 has some 1 ≤ x < n with x ‖ (n - x) prime.
It fails at n = 4477: each of the 4476 concatenations has a divisor between 2 and 101, checked by
the kernel.
-/

namespace OMA.A087556
open OMA.S_oeis_a087556

/-- The number of decimal digits of `y`, for `1 ≤ y < 10000`. -/
def len (y : ℕ) : ℕ := if y < 10 then 1 else if y < 100 then 2 else if y < 1000 then 3 else 4

lemma digits_length (y : ℕ) (h1 : 1 ≤ y) (h2 : y < 10000) : (Nat.digits 10 y).length = len y := by
  rw [Nat.length_digits 10 y (by norm_num) (by omega)]
  unfold len
  split_ifs with ha hb hc
  · rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 0) (by simpa using h1) (by simpa using ha)]
  · rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 1) (by norm_num; omega) (by norm_num; omega)]
  · rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 2) (by norm_num; omega) (by norm_num; omega)]
  · rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 3) (by norm_num; omega) (by norm_num; omega)]

/-- The concatenation `x ‖ (4477 - x)` with the digit count computed by `len`. -/
def catL (x : ℕ) : ℕ := x * 10 ^ len (4477 - x) + (4477 - x)

set_option maxRecDepth 200000 in
/-- Every `x ‖ (4477 - x)`, `1 ≤ x < 4477`, has a divisor `d` with `2 ≤ d ≤ 101`. -/
lemma all_composite :
    (List.range 4477).all (fun x => x == 0 ||
      (List.range 102).any (fun d => 2 ≤ d && d < catL x && catL x % d == 0)) = true := by
  decide

theorem result : ¬ (type_of% @OMA.S_oeis_a087556.main) := by
  intro h
  obtain ⟨x, hx1, hx2, hp⟩ := h 4477 (by norm_num) (by norm_num)
  have hcat : cat x (4477 - x) = catL x := by
    rw [cat, catL, digits_length _ (by omega) (by omega)]
  rw [hcat] at hp
  have hall := List.all_eq_true.1 all_composite x (List.mem_range.2 hx2)
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at hall
  rcases hall with h0 | ⟨d, -, ⟨⟨hd2, hdlt⟩, hmod⟩⟩
  · omega
  · have hdvd : d ∣ catL x := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h1 <;> omega

end OMA.A087556

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a087556.main) := OMA.A087556.result
