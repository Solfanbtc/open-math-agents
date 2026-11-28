import OMAStatements.S_oeis_a339210

/-! OEIS A339210: `a(p) = 2` for every prime `p > 5`.

The term `k = 0` is `A010815(0) = 1`. For `1 ≤ k ≤ (p + 1) / 2`, suppose `j (3 j - 1) = 2 p k`.
If `p ∣ j` then `j ≠ 0` and `|j (3 j - 1)| ≥ 3 p - 1 > p + 1 ≥ 2 k`, impossible. Otherwise
`3 j - 1 = p t` and `j t = 2 k`, so `6 k = p t ^ 2 + t ≤ 3 p + 3`, which forces `t = ± 1`. For
`p = 6 s + 1` only `t = -1`, `j = -2 s`, `k = s` survives; for `p = 6 s + 5` only `t = 1`,
`j = 2 s + 2`, `k = s + 1`. In both cases `j` is even, so that term is `1`, and all the other
terms vanish. -/

namespace OpenMath.A339210

open OMA.S_oeis_a339210

private theorem pent_eval (m : ℕ) (j0 : ℤ) (hj0 : j0 * (3 * j0 - 1) = 2 * (m : ℤ))
    (huniq : ∀ j : ℤ, j * (3 * j - 1) = 2 * (m : ℤ) → j = j0) (hev : Even j0) :
    pentCoeff m = 1 := by
  unfold pentCoeff
  rw [Finset.sum_eq_single j0]
  · rw [if_pos hj0]
    exact (Int.natAbs_even.2 hev).neg_one_pow
  · intro j _ hj
    exact if_neg fun h => hj (huniq j h)
  · intro hn
    exfalso
    apply hn
    have hm0 : (0 : ℤ) ≤ m := Nat.cast_nonneg m
    rw [Finset.mem_Icc]
    rcases (show j0 ≤ -1 ∨ j0 = 0 ∨ 1 ≤ j0 by omega) with h | h | h <;>
      constructor <;> nlinarith

private theorem pent_none (m : ℕ) (h : ∀ j : ℤ, j * (3 * j - 1) ≠ 2 * (m : ℤ)) :
    pentCoeff m = 0 :=
  Finset.sum_eq_zero fun j _ => if_neg (h j)

private theorem pent_zero : pentCoeff 0 = 1 :=
  pent_eval 0 0 (by norm_num) (fun j hj => by
    have h0 : j * (3 * j - 1) = 0 := by
      rw [hj]
      simp
    rcases mul_eq_zero.1 h0 with h | h
    · exact h
    · omega) ⟨0, by simp⟩

/-- The only solutions of `j (3 j - 1) = 2 p c` with `1 ≤ c ≤ (p + 1) / 2`. -/
private theorem uniq (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) (j : ℤ) (c : ℕ) (hc1 : 1 ≤ c)
    (hc2 : 2 * c ≤ p + 1) (h : j * (3 * j - 1) = 2 * (p : ℤ) * c) :
    (3 * j = 1 - p ∧ -j = 2 * c) ∨ (3 * j = p + 1 ∧ j = 2 * c) := by
  have hpz : (5 : ℤ) < p := by exact_mod_cast hp5
  have hcz1 : (1 : ℤ) ≤ c := by exact_mod_cast hc1
  have hcz2 : 2 * (c : ℤ) ≤ p + 1 := by exact_mod_cast hc2
  have hp0 : (p : ℤ) ≠ 0 := by positivity
  have hpnn : (0 : ℤ) ≤ p := by positivity
  have hdvd : (p : ℤ) ∣ j * (3 * j - 1) := ⟨2 * c, by rw [h]; ring⟩
  rcases Int.Prime.dvd_mul' hp hdvd with ⟨u, hu⟩ | ⟨t, ht⟩
  · exfalso
    rw [hu] at h
    have h' : u * (3 * (p * u) - 1) = 2 * c := by
      apply mul_left_cancel₀ hp0
      linear_combination h
    rcases (show u ≤ -1 ∨ u = 0 ∨ 1 ≤ u by omega) with hu1 | hu0 | hu1
    · have hA : (p : ℤ) * 1 ≤ p * (u * u) := mul_le_mul_of_nonneg_left (by nlinarith) hpnn
      nlinarith
    · rw [hu0] at h'
      omega
    · have hB : (p : ℤ) * u ≤ p * (u * u) := mul_le_mul_of_nonneg_left (by nlinarith) hpnn
      nlinarith [mul_nonneg (sub_nonneg.2 hu1) (sub_nonneg.2 hpz.le)]
  · have h' : j * t = 2 * c := by
      apply mul_left_cancel₀ hp0
      have : j * (p * t) = 2 * p * c := by
        rw [← ht]
        exact h
      linear_combination this
    have h6 : 6 * (c : ℤ) = p * t * t + t := by linear_combination (-3 : ℤ) * h' + t * ht
    rcases (show t ≤ -2 ∨ t = -1 ∨ t = 0 ∨ t = 1 ∨ 2 ≤ t by omega) with
      ht2 | ht1 | ht0 | ht1 | ht2
    · exfalso
      have hC : (p : ℤ) * (-2 * t) ≤ p * (t * t) := mul_le_mul_of_nonneg_left (by nlinarith) hpnn
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ -t - 2 by linarith) (show (0 : ℤ) ≤ p - 5 by linarith)]
    · left
      subst ht1
      constructor <;> linarith
    · exfalso
      subst ht0
      omega
    · right
      subst ht1
      constructor <;> linarith
    · exfalso
      have hD : (p : ℤ) * 4 ≤ p * (t * t) := mul_le_mul_of_nonneg_left (by nlinarith) hpnn
      nlinarith

private theorem a_eq (p k0 : ℕ) (j0 : ℤ) (hk0 : 1 ≤ k0) (hk0' : 2 * k0 ≤ p + 1)
    (hj0 : j0 * (3 * j0 - 1) = 2 * (p : ℤ) * k0) (hev : Even j0)
    (huniq : ∀ (j : ℤ) (c : ℕ), 1 ≤ c → 2 * c ≤ p + 1 → j * (3 * j - 1) = 2 * (p : ℤ) * c →
      j = j0 ∧ c = k0) : a p = 2 := by
  unfold a
  have hmem0 : 0 ∈ Finset.range ((p + 1) / 2 + 1) := Finset.mem_range.2 (by omega)
  have hmemk : k0 ∈ Finset.range ((p + 1) / 2 + 1) := Finset.mem_range.2 (by omega)
  rw [Finset.sum_eq_add 0 k0 (by omega) ?_ (fun h => absurd hmem0 h) (fun h => absurd hmemk h)]
  · rw [mul_zero, pent_zero, pent_eval (p * k0) j0 (by push_cast; linarith) ?_ hev]
    · norm_num
    · intro j hj
      push_cast at hj
      exact (huniq j k0 hk0 hk0' (by linarith)).1
  · intro c hc hck
    rw [Finset.mem_range] at hc
    apply pent_none
    intro j hj
    push_cast at hj
    exact hck.2 (huniq j c (by omega) (by omega) (by linarith)).2

theorem main : ∀ p : ℕ, p.Prime → 5 < p → a p = 2 := by
  intro p hp hp5
  have h2 : ¬2 ∣ p := fun h => by
    rcases hp.eq_one_or_self_of_dvd 2 h with h' | h' <;> omega
  have h3 : ¬3 ∣ p := fun h => by
    rcases hp.eq_one_or_self_of_dvd 3 h with h' | h' <;> omega
  have hu := uniq p hp hp5
  rcases (show p % 6 = 1 ∨ p % 6 = 5 by omega) with hr | hr
  · obtain ⟨s, rfl⟩ : ∃ s, p = 6 * s + 1 := ⟨p / 6, by omega⟩
    refine a_eq _ s (-2 * (s : ℤ)) (by omega) (by omega) (by push_cast; ring) ⟨-(s : ℤ), by ring⟩ ?_
    intro j c hc1 hc2 hj
    rcases hu j c hc1 hc2 hj with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · push_cast at e1
      constructor <;> omega
    · push_cast at e1
      omega
  · obtain ⟨s, rfl⟩ : ∃ s, p = 6 * s + 5 := ⟨p / 6, by omega⟩
    refine a_eq _ (s + 1) (2 * (s : ℤ) + 2) (by omega) (by omega) (by push_cast; ring)
      ⟨(s : ℤ) + 1, by ring⟩ ?_
    intro j c hc1 hc2 hj
    rcases hu j c hc1 hc2 hj with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · push_cast at e1
      omega
    · push_cast at e1
      constructor <;> omega

end OpenMath.A339210

theorem OMA.solution : type_of% @OMA.S_oeis_a339210.main := OpenMath.A339210.main
