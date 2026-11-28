import Mathlib

/-!
# A168253: a(n) is the smallest prime q such that, for the previous prime p and the following prime r, the fraction (q-p)/(r-q) has denominat

Source: https://oeis.org/A168253
Credit: @Solfanbtc

`a(n)` is the smallest prime `q` such that, for the previous prime `p` and the following prime `r`,
the fraction `(q - p)/(r - q)` (in lowest terms) has denominator `n`, or 0 if no such prime exists.
Data: 5, 3, 23, 89, 139, 199, 113, 1933, ... (e.g. `a(2) = 3`: `(3-2)/(5-3) = 1/2`).

Conjecture (V. Shevelev, OEIS A168253): `a(n) > 0` for all `n ≥ 1`, i.e. for every `n ≥ 1` there
are three consecutive primes `p < q < r` with `den((q - p)/(r - q)) = n`.
(Not implied by Dickson's conjecture via a short argument: Dickson gives prime triples with
prescribed differences, but not consecutive ones.)
-/

namespace OMA.S_oeis_a168253

/-- Shevelev's conjecture. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧
    (∀ m, p < m → m < q → ¬ m.Prime) ∧ (∀ m, q < m → m < r → ¬ m.Prime) ∧
    (((q : ℚ) - p) / ((r : ℚ) - q)).den = n := by
  sorry

end OMA.S_oeis_a168253
