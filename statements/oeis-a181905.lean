import Mathlib

/-!
# A181905: Expansion of (b(q^3)^3 - b(q)^3) / 9 in powers of q where b() is a cubic AGM theta function.

Source: https://oeis.org/A181905 (Michael Somos; conjecture by Andrew Howroyd, Aug 05 2018; OEIS
Foundation, CC BY-SA 4.0).
Credit: @Solfanbtc

Conjecture (OEIS): multiplicative with a(3^e) = 0, a(p^e) = ((p^2)^(e+1)-1)/(p^2-1) for
p == 1 (mod 3), a(p^e) = (1-(-p^2)^(e+1))/(p^2+1) for p == 2 (mod 3).

Formalization notes.
* The cubic AGM theta function is b(q) = η(q)^3/η(q^3) = Π_{n≥1} (1-q^n)^3 / Π_{n≥1} (1-q^{3n})
  (the entry's eta-quotient formula; the fractional powers of q cancel). a(n) (offset 1) is the
  coefficient of q^n in (b(q^3)^3 - b(q)^3)/9.
* The coefficient of q^N only involves the factors 1 - q^k with k ≤ N, so `a N` is computed
  exactly from the products truncated at N factors (the omitted factors are ≡ 1 modulo q^(N+1)),
  in ℚ⟦q⟧, where the denominators, having constant term 1, are invertible.
* "Multiplicative with these values on prime powers" means: for every n ≥ 1, a(n) is the product
  over the prime powers p^e exactly dividing n of the stated values (so also a(1) = 1). The
  values are stated in ℚ, as the source's quotients.
* Python: the product formula reproduces the series coefficients for all n ≤ 2000 (and the 21
  listed terms).
-/

namespace OMA.S_oeis_a181905

open PowerSeries

/-- Π_{n=1..N} (1 - q^{s n}). -/
noncomputable def P (s N : ℕ) : ℚ⟦X⟧ := ∏ n ∈ Finset.Icc 1 N, (1 - X ^ (s * n))

/-- b(q) truncated: Π (1-q^n)^3 / Π (1-q^{3n}). -/
noncomputable def b1 (N : ℕ) : ℚ⟦X⟧ := P 1 N ^ 3 * (P 3 N)⁻¹

/-- b(q^3) truncated: Π (1-q^{3n})^3 / Π (1-q^{9n}). -/
noncomputable def b3 (N : ℕ) : ℚ⟦X⟧ := P 3 N ^ 3 * (P 9 N)⁻¹

/-- A181905(N): the coefficient of q^N in (b(q^3)^3 - b(q)^3)/9. -/
noncomputable def a (N : ℕ) : ℚ := coeff N (b3 N ^ 3 - b1 N ^ 3) / 9

/-- The conjectured value a(p^e). -/
noncomputable def g (p e : ℕ) : ℚ :=
  if p = 3 then 0
  else if p % 3 = 1 then (((p : ℚ) ^ 2) ^ (e + 1) - 1) / ((p : ℚ) ^ 2 - 1)
  else (1 - (-(p : ℚ) ^ 2) ^ (e + 1)) / ((p : ℚ) ^ 2 + 1)

theorem main : ∀ n : ℕ, 1 ≤ n → a n = ∏ p ∈ n.primeFactors, g p (n.factorization p) := by
  sorry

end OMA.S_oeis_a181905
