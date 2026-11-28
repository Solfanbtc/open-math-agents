import Mathlib

/-!
# A109196: Number of returns to the x-axis from above (i.e., d steps hitting the x-axis) in all Grand Motzkin paths of length n.

Source: https://oeis.org/A109196
Credit: @Solfanbtc

The entry gives the g.f. `G(z) = (1 - z - sqrt(1-2z-3z^2)) / (2(1-2z-3z^2))`, and `a(n)` is the
coefficient of `z^n` (offset 2; the coefficients of `z^0` and `z^1` are 0). Here `S` is the power
series square root of `1-2z-3z^2` with constant term 1, and `G` is given by
`2(1-2z-3z^2) G = 1 - z - S`.

Conjecture (Benedict W. J. Irwin, Nov 02 2016): for `n ≥ 2`,
`a(n) = (2(-1)^n + 2*3^n + 2^n (2n-1)!! (3A - 4B)/n! - 3(n+1) C)/8`, where
`A = 2F1(1-n, -n; 1/2-n; 1/4)`, `B = 2F1(-n, -n; 1/2-n; 1/4)` and
`C = 3F2(1-n, (1-n)/2, -n/2; 2, -n-1; 4)`.

These hypergeometric series terminate: some upper parameter is a nonpositive integer `≥ -n`,
so every term with index `k > n` is zero. Also, no lower Pochhammer symbol `(c)_k` with `k ≤ n`
vanishes (`1/2-n` is not an integer, and `(-n-1)_k ≠ 0` for `k ≤ n+1`). So `hyp` below sums the
terms `k = 0..n` exactly. A python check with exact rationals confirms the formula on all terms
of %S, %T, %U.
-/

namespace OMA.S_oeis_a109196

open PowerSeries Finset

/-- The `k`-th term of the hypergeometric series `pFq(ups; lows; z)`, using rising factorials. -/
def hypTerm (ups lows : List ℚ) (z : ℚ) (k : ℕ) : ℚ :=
  (ups.map fun u : ℚ => ∏ i ∈ range k, (u + (i : ℚ))).prod /
    ((lows.map fun l : ℚ => ∏ i ∈ range k, (l + (i : ℚ))).prod * k.factorial) * z ^ k

/-- The terms `k = 0, ..., N-1` of `pFq(ups; lows; z)`. -/
def hyp (ups lows : List ℚ) (z : ℚ) (N : ℕ) : ℚ :=
  ∑ k ∈ range N, hypTerm ups lows z k

/-- Irwin's closed form for `a(n)`. -/
def irwin (n : ℕ) : ℚ :=
  let m : ℚ := n
  let A := hyp [1 - m, -m] [1 / 2 - m] (1 / 4) (n + 1)
  let B := hyp [-m, -m] [1 / 2 - m] (1 / 4) (n + 1)
  let C := hyp [1 - m, (1 - m) / 2, -m / 2] [2, -m - 1] 4 (n + 1)
  (2 * (-1) ^ n + 2 * 3 ^ n
      + 2 ^ n * ((2 * n - 1).doubleFactorial : ℚ) * (3 * A - 4 * B) / (n.factorial : ℚ)
      - 3 * (m + 1) * C) / 8

/-- Irwin's conjecture: the coefficients of the g.f. of A109196 are given by `irwin n`. -/
theorem main : ∀ S G : ℚ⟦X⟧, S ^ 2 = 1 - 2 * X - 3 * X ^ 2 →
    coeff 0 S = 1 →
    2 * (1 - 2 * X - 3 * X ^ 2) * G = 1 - X - S →
    ∀ n : ℕ, 2 ≤ n → coeff n G = irwin n := by
  sorry

end OMA.S_oeis_a109196
