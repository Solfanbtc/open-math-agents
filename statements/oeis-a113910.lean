import Mathlib

/-!
# A113910: Integers of the form (Lucas(i+1) - 2*A006206(i+2))/(A006206(i+2) - A006206(i)), i > 2; Lucas = A000204.

Source: https://oeis.org/A113910
Credit: @Solfanbtc

`L(n) = F(n-1) + F(n+1)` are the Lucas numbers A000204 (`n ≥ 1`), and
`b(n) = A006206(n) = (1/n) Σ_{d ∣ n} μ(n/d) L(d)`. For `i > 2` let
`T(i) = (L(i+1) - 2 b(i+2)) / (b(i+2) - b(i))` (a rational number). The sequence lists the values
`T(i)` that are integers, in order of increasing `i`: `a(k) = T(i_k)` where `i_k` is the `k`-th
`i ≥ 3` with `T(i) ∈ ℤ` (`Nat.nth` at `k - 1`). Checked with python (exact rationals): this
reproduces every term of %S, %T, %U, and for `i < 3000` the integer values are `T(i) = i` except
`T(4) = 7` and `T(8) = 9`. The entry shows that `T(p) = p` when `p, p + 2` are twin primes.

Conjecture (Creighton Dement, in the entry): `a(n+4) = A001359(n+2)`, the `(n+2)`-th lesser twin
prime. Taken "for all n" this fails at `n = 0` (`a(4) = 9`, `A001359(2) = 5`); it holds for
`n ≥ 1` in the data (`a(5) = 11 = A001359(3)`, …), which is what is stated (python: for all
`n ≥ 1` with `i_{n+4} < 3000`).
-/

namespace OMA.S_oeis_a113910

/-- Lucas numbers `L(n) = F(n-1) + F(n+1)`. -/
def L (n : ℕ) : ℚ := Nat.fib (n - 1) + Nat.fib (n + 1)

/-- A006206: `b(n) = (1/n) Σ_{d ∣ n} μ(n/d) L(d)`. -/
noncomputable def b (n : ℕ) : ℚ :=
  (∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℚ) * L d) / n

/-- `T(i) = (L(i+1) - 2 b(i+2)) / (b(i+2) - b(i))`. -/
noncomputable def T (i : ℕ) : ℚ := (L (i + 1) - 2 * b (i + 2)) / (b (i + 2) - b i)

/-- The indices `i > 2` with `T(i)` an integer. -/
def IsIntIndex (i : ℕ) : Prop := 3 ≤ i ∧ ∃ z : ℤ, T i = z

/-- `a(n+4) = A001359(n+2)` for `n ≥ 1`. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    T (Nat.nth IsIntIndex (n + 3)) = (Nat.nth (fun p => p.Prime ∧ (p + 2).Prime) (n + 1) : ℚ) := by
  sorry

end OMA.S_oeis_a113910
