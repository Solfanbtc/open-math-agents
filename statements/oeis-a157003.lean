import Mathlib

/-!
# A157003: Transform of Catalan numbers whose Hankel transform gives the Somos-4 sequence.

Source: https://oeis.org/A157003 (Paul Barry; conjecture by R. J. Mathar, Nov 19 2014; OEIS
Foundation, CC BY-SA 4.0).
Credit: @Solfanbtc

Conjecture (OEIS): (n+1)*a(n) +(n+2)*a(n-1) +(-21*n+29)*a(n-2) +(3*n-16)*a(n-3)
+40*(n-3)*a(n-4) +2*(-2*n+7)*a(n-5) +10*(-2*n+9)*a(n-6) = 0.

Formalization notes.
* a(n) is defined by the entry's formula
  a(n) = Σ_{k=0..n} (-1)^((n-k)/2) (1+(-1)^(n-k)) C(k, ⌊(n-k)/2⌋) A000108(k) / 2,
  i.e. the sum over k ≤ n with n - k even of (-1)^((n-k)/2) C(k, (n-k)/2) Catalan(k) (the image
  of the Catalan numbers under the Riordan array (1, x(1-x^2)), g.f. c(x(1-x^2))). Catalan
  numbers are Mathlib's `catalan`.
* The recurrence involves a(n-6), so it is stated for n ≥ 6 (offset 0), in ℤ.
* The entry's empirical Dyck-path interpretations (David Scambler) are separate claims and are
  not stated here.
* Python: the formula reproduces the 28 listed terms and the recurrence holds for 6 ≤ n < 300.
-/

namespace OMA.S_oeis_a157003

/-- A157003(n). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ (Finset.range (n + 1)).filter (fun k => (n - k) % 2 = 0),
    (-1) ^ ((n - k) / 2) * (k.choose ((n - k) / 2) : ℤ) * (catalan k : ℤ)

theorem main : ∀ n : ℕ, 6 ≤ n →
    ((n : ℤ) + 1) * a n + ((n : ℤ) + 2) * a (n - 1) + (-21 * (n : ℤ) + 29) * a (n - 2) +
      (3 * (n : ℤ) - 16) * a (n - 3) + 40 * ((n : ℤ) - 3) * a (n - 4) +
      2 * (-2 * (n : ℤ) + 7) * a (n - 5) + 10 * (-2 * (n : ℤ) + 9) * a (n - 6) = 0 := by
  sorry

end OMA.S_oeis_a157003
