import Mathlib

/-!
# A156170: G.f.: exp( Sum_{n>=1} [Sum_{k>=1} k^n*x^k]^n/n ), a power series in x with integer coefficients.

Source: https://oeis.org/A156170
Credit: @Solfanbtc

Claim (entry formula, conjectured by Vaclav Kotesovec, 2017): log(a(n)) ~ n²·log(2)/4.

Definition. Let L(x) = Σ_{m≥1} S_m(x)^m / m with S_m(x) = Σ_{k≥1} k^m x^k; S_m(x)^m starts at
x^m, so [x^n] L(x) involves only m ≤ n. With b(n) = n·[x^n] L(x) (A276750) and A(x) = exp(L(x)),
the identity x·A'(x) = (x·L'(x))·A(x) gives a(0) = 1 and n·a(n) = Σ_{k=1..n} b(k)·a(n-k), which
determines A = exp(L) uniquely. The definitions below follow this, with
[x^n] S_m(x)^j computed by convolution, in ℚ. A python run reproduces the 12 listed terms
1, 1, 3, 10, 41, 219, ..., 6663089873 (all values are integers), and
log(a(n)) / (n² log(2)/4) is 1.089, 1.034, 1.013, 1.008 at n = 10, 20, 40, 60.
-/

namespace OMA.S_oeis_a156170

/-- [x^n] S_m(x)^j, with S_m(x) = Σ_{k≥1} k^m x^k. -/
def P (m : ℕ) : ℕ → ℕ → ℕ
  | 0, n => if n = 0 then 1 else 0
  | j + 1, n => ∑ k ∈ Finset.Icc 1 n, k ^ m * P m j (n - k)

/-- b(n) = n·[x^n] L(x) = Σ_{m=1..n} (n/m)·[x^n] S_m(x)^m. -/
def b (n : ℕ) : ℚ := ∑ m ∈ Finset.Icc 1 n, ((n : ℚ) / m) * P m m n

/-- `vals n = [a(0), ..., a(n)]`. -/
def vals : ℕ → List ℚ
  | 0 => [1]
  | n + 1 =>
    let l := vals n
    l ++ [(∑ k ∈ Finset.Icc 1 (n + 1), b k * l.getD (n + 1 - k) 0) / (n + 1)]

/-- A156170(n). -/
def a (n : ℕ) : ℚ := (vals n).getD n 0

theorem main :
    Filter.Tendsto (fun n : ℕ => Real.log (a n : ℝ) / ((n : ℝ) ^ 2 * Real.log 2 / 4))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a156170
