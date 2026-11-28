import OMAStatements.S_oeis_a258899

/-! OEIS A258899: modulo `k`, `a(n + φ(k)) ≡ a(n)` for all large `n`.

For `N ≥ 2 k + 4`, the divisors `m = 1` and `m = N` contribute `2` and `2 ^ N`. Any other divisor
`m` has cofactor `q = N / m ≥ 2`, and `(m - 2) (q - 2) ≥ 0` gives `m + q + k ≤ N`, so
`m! q! k! ∣ N!` and `k` divides `N! / (m! q!)`. Hence `a N ≡ 2 + 2 ^ N (mod k)`. Writing
`k = 2 ^ e o` with `o` odd, `2 ^ (M + φ k) ≡ 2 ^ M` modulo `o` by Euler (`φ o ∣ φ k`) and
modulo `2 ^ e` once `M ≥ k > e`. -/

namespace OpenMath.A258899

open Finset OMA.S_oeis_a258899

private theorem mid_dvd (k N m : ℕ) (hk : 1 ≤ k) (hN : 2 * k + 4 ≤ N) (hm : m ∣ N)
    (h1 : 1 < m) (h2 : m < N) : k ∣ N.factorial / (m.factorial * (N / m).factorial) := by
  obtain ⟨q, hq⟩ := hm
  have hm0 : 0 < m := by omega
  have hqN : N / m = q := by rw [hq, Nat.mul_div_cancel_left _ hm0]
  rw [hqN]
  have hq2 : 2 ≤ q := by
    rcases (show q = 0 ∨ q = 1 ∨ 2 ≤ q by omega) with h | h | h
    · rw [h, mul_zero] at hq
      omega
    · rw [h, mul_one] at hq
      omega
    · exact h
  have hm2 : 2 ≤ m := h1
  have hsum : m + q + k ≤ N := by nlinarith [hm2, hq2]
  have hfac : m.factorial * q.factorial * k.factorial ∣ N.factorial :=
    ((mul_dvd_mul_right (Nat.factorial_mul_factorial_dvd_factorial_add m q) _).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add (m + q) k)).trans
      (Nat.factorial_dvd_factorial hsum)
  exact Nat.dvd_div_of_mul_dvd ((mul_dvd_mul_left _ (Nat.dvd_factorial hk le_rfl)).trans hfac)

private theorem a_mod (k N : ℕ) (hk : 1 ≤ k) (hN : 2 * k + 4 ≤ N) :
    a N ≡ 2 + 2 ^ N [MOD k] := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have h1mem : 1 ∈ (n + 1).divisors := Nat.mem_divisors.2 ⟨one_dvd _, by omega⟩
  have hNmem : n + 1 ∈ (n + 1).divisors := Nat.mem_divisors.2 ⟨dvd_rfl, by omega⟩
  have hg : ∑ m ∈ (n + 1).divisors,
      ((if m = 1 then 2 else 0) + (if m = n + 1 then 2 ^ (n + 1) else 0)) = 2 + 2 ^ (n + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos h1mem,
      if_pos hNmem]
  rw [a, ← hg]
  unfold Nat.ModEq
  conv_lhs => rw [Finset.sum_nat_mod]
  conv_rhs => rw [Finset.sum_nat_mod]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmd := Nat.dvd_of_mem_divisors hm
  have hmle := Nat.le_of_dvd (by omega) hmd
  have hmpos := Nat.pos_of_mem_divisors hm
  rcases (show m = 1 ∨ m = n + 1 ∨ (1 < m ∧ m < n + 1) by omega) with h | h | ⟨h1, h2⟩
  · subst h
    have hne : (1 : ℕ) ≠ n + 1 := by omega
    rw [if_pos rfl, if_neg hne, add_zero, Nat.div_one, Nat.factorial_one, one_mul,
      Nat.div_self (Nat.factorial_pos _), pow_one, mul_one]
  · subst h
    have hne : n + 1 ≠ 1 := by omega
    rw [if_neg hne, if_pos rfl, zero_add, Nat.div_self (show 0 < n + 1 by omega),
      Nat.factorial_one, mul_one, Nat.div_self (Nat.factorial_pos _), mul_one]
  · rw [if_neg (by omega), if_neg (by omega), add_zero, Nat.zero_mod]
    exact Nat.mod_eq_zero_of_dvd ((mid_dvd k (n + 1) m hk hN hmd h1 h2).mul_left _)

private theorem pow_period (k M : ℕ) (hk : 1 ≤ k) (hM : k ≤ M) :
    2 ^ (M + Nat.totient k) ≡ 2 ^ M [MOD k] := by
  obtain ⟨e, o, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show k ≠ 0 by omega)
  have hcop : Nat.Coprime (2 ^ e) o := Nat.Coprime.pow_left e (Nat.coprime_two_left.2 ho)
  refine (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨?_, ?_⟩
  · have he : e ≤ M := by
      have h1 : e < 2 ^ e := Nat.lt_two_pow_self
      have h2 : 2 ^ e ≤ 2 ^ e * o := Nat.le_mul_of_pos_right _ ho.pos
      omega
    have d1 : 2 ^ e ∣ 2 ^ M := Nat.pow_dvd_pow 2 he
    have d2 : 2 ^ e ∣ 2 ^ (M + Nat.totient (2 ^ e * o)) := Nat.pow_dvd_pow 2 (by omega)
    exact (Nat.modEq_zero_iff_dvd.2 d2).trans (Nat.modEq_zero_iff_dvd.2 d1).symm
  · obtain ⟨c, hc⟩ : Nat.totient o ∣ Nat.totient (2 ^ e * o) :=
      Nat.totient_dvd_of_dvd (dvd_mul_left o _)
    have hE : 2 ^ Nat.totient o ≡ 1 [MOD o] :=
      Nat.ModEq.pow_totient (Nat.coprime_two_left.2 ho)
    have h1 : 2 ^ Nat.totient (2 ^ e * o) ≡ 1 [MOD o] := by
      rw [hc, pow_mul]
      simpa using hE.pow c
    calc 2 ^ (M + Nat.totient (2 ^ e * o)) = 2 ^ M * 2 ^ Nat.totient (2 ^ e * o) :=
          pow_add _ _ _
      _ ≡ 2 ^ M * 1 [MOD o] := h1.mul_left _
      _ = 2 ^ M := mul_one _

theorem main :
    ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → a (n + Nat.totient k) ≡ a n [MOD k] := by
  intro k hk
  refine ⟨2 * k + 4, fun n hn => ?_⟩
  have h1 := a_mod k (n + Nat.totient k) hk (by omega)
  have h2 := a_mod k n hk hn
  have h3 := pow_period k n hk (by omega)
  exact h1.trans ((Nat.ModEq.add_left 2 h3).trans h2.symm)

end OpenMath.A258899

theorem OMA.solution : type_of% @OMA.S_oeis_a258899.main := OpenMath.A258899.main
