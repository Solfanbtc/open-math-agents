import OMAStatements.S_oeis_a327123

/-! OEIS A327123: `a(n) = ∑_{k=1}^{n} sin(gcd(k, n) π / 2)`.

Let `χ d = (-1) ^ ((d - 1) / 2)` for odd `d` and `0` for even `d`, so `sin (d π / 2) = χ d` (reduce
`d` modulo `4`). The right side is `∑_{k < n} χ (gcd(n, k))` (the terms `k = n` and `k = 0` agree).
Grouping by `d = gcd(n, k)`, which divides `n`, and using `#{k < n | gcd(n, k) = d} = φ(n / d)`, it
becomes `∑_{d ∣ n} φ(n / d) χ d = ∑_{k ∣ n} χ(n / k) φ(k)`, which is the definition of `a n`. -/

namespace OpenMath.A327123

open Finset OMA.S_oeis_a327123

private noncomputable def chi (d : ℕ) : ℝ :=
  if d % 2 = 1 then (-1 : ℝ) ^ ((d - 1) / 2) else 0

private theorem sin_chi (d : ℕ) : Real.sin ((d : ℝ) * Real.pi / 2) = chi d := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ d = 4 * q + r :=
    ⟨d / 4, d % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod d 4).symm⟩
  have e : ((4 * q + r : ℕ) : ℝ) * Real.pi / 2 =
      (r : ℝ) * Real.pi / 2 + (q : ℕ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [e, Real.sin_add_nat_mul_two_pi]
  unfold chi
  interval_cases r
  · rw [if_neg (by omega)]
    simp
  · rw [if_pos (by omega), show (4 * q + 1 - 1) / 2 = 2 * q by omega, pow_mul]
    simp
  · rw [if_neg (by omega), show ((2 : ℕ) : ℝ) * Real.pi / 2 = Real.pi by push_cast; ring,
      Real.sin_pi]
  · rw [if_pos (by omega), show (4 * q + 3 - 1) / 2 = 2 * q + 1 by omega, pow_succ, pow_mul,
      show ((3 : ℕ) : ℝ) * Real.pi / 2 = Real.pi / 2 + Real.pi by push_cast; ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
    simp

private theorem sum_Icc_one (f : ℕ → ℝ) : ∀ n : ℕ, ∑ k ∈ Icc 1 n, f k = ∑ k ∈ range n, f (k + 1)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega), sum_Icc_one f n, Finset.sum_range_succ]

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      (a n : ℝ) = ∑ k ∈ Finset.Icc 1 n, Real.sin ((Nat.gcd k n : ℝ) * Real.pi / 2) := by
  intro n hn
  simp_rw [sin_chi]
  have hIcc : ∑ k ∈ Icc 1 n, chi (Nat.gcd k n) = ∑ k ∈ range n, chi (Nat.gcd n k) := by
    rw [sum_Icc_one (fun k => chi (Nat.gcd k n)) n]
    have h1 := Finset.sum_range_succ (fun k => chi (Nat.gcd n k)) n
    have h2 := Finset.sum_range_succ' (fun k => chi (Nat.gcd n k)) n
    simp only [Nat.gcd_self, Nat.gcd_zero_right] at h1 h2
    have h3 : ∑ k ∈ range n, chi (Nat.gcd (k + 1) n) = ∑ k ∈ range n, chi (Nat.gcd n (k + 1)) :=
      Finset.sum_congr rfl fun k _ => by rw [Nat.gcd_comm]
    rw [h3]
    linarith
  have hfib : ∑ k ∈ range n, chi (Nat.gcd n k) =
      ∑ d ∈ n.divisors, (Nat.totient (n / d) : ℝ) * chi d := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun k => Nat.gcd n k) (t := n.divisors)
      (fun k _ => Nat.mem_divisors.2 ⟨Nat.gcd_dvd_left n k, by omega⟩)]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hc : ∀ k ∈ (range n).filter (fun k => Nat.gcd n k = d), chi (Nat.gcd n k) = chi d :=
      fun k hk => by rw [(Finset.mem_filter.1 hk).2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul,
      Nat.totient_div_of_dvd (Nat.dvd_of_mem_divisors hd)]
  have hdiv : ∑ d ∈ n.divisors, (Nat.totient (n / d) : ℝ) * chi d =
      ∑ k ∈ n.divisors, chi (n / k) * (Nat.totient k : ℝ) := by
    rw [← Nat.sum_div_divisors n (fun k => chi (n / k) * (Nat.totient k : ℝ))]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (by omega), mul_comm]
  have hLHS : (a n : ℝ) = ∑ k ∈ n.divisors, chi (n / k) * (Nat.totient k : ℝ) := by
    unfold a chi
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  rw [hLHS, hIcc, hfib, hdiv]

end OpenMath.A327123

theorem OMA.solution : type_of% @OMA.S_oeis_a327123.main := OpenMath.A327123.main
