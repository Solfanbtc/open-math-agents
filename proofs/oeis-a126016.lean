import OMAStatements.S_oeis_a126016
import Mathlib

/-!
For distinct primes p, q the proper divisors of p q are 1, p, q, so s(p q) = 1 + p + q = t, and the
aliquot sequence of p q continues as that of t, which never reaches 1.
-/

namespace OMA.A126016
open OMA.S_oeis_a126016 ArithmeticFunction

/-- For distinct primes, `s(p q) = 1 + p + q`. -/
lemma s_mul_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    s (p * q) = 1 + p + q := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hne
  have hsig : ∑ d ∈ (p * q).divisors, d = (1 + p) * (1 + q) := by
    rw [← sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime hcop]
    have h1 : ArithmeticFunction.sigma 1 p = 1 + p := by
      have := sigma_apply_prime_pow (k := 1) hp (i := 1)
      simpa [Finset.sum_range_succ] using this
    have h2 : ArithmeticFunction.sigma 1 q = 1 + q := by
      have := sigma_apply_prime_pow (k := 1) hq (i := 1)
      simpa [Finset.sum_range_succ] using this
    rw [h1, h2]
  have hsplit := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := p * q)
  unfold s
  have : (1 + p) * (1 + q) = 1 + p + q + p * q := by ring
  omega

theorem result : type_of% @OMA.S_oeis_a126016.main := by
  intro t ht _ p q hp hq hne hsum
  have ht1 : 1 ≤ t := ht.1
  have hs : s (p * q) = t := by rw [s_mul_primes p q hp hq hne]; omega
  refine ⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hp.ne_zero hq.ne_zero), ?_⟩
  intro k
  cases k with
  | zero =>
    show p * q ≠ 1
    have := Nat.mul_le_mul hp.two_le hq.two_le
    omega
  | succ k =>
    rw [Function.iterate_succ_apply, hs]
    exact ht.2 k

end OMA.A126016

theorem OMA.solution : type_of% @OMA.S_oeis_a126016.main := OMA.A126016.result
