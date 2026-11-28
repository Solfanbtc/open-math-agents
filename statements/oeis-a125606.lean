import Mathlib

/-!
# A125606: Row sums of A125605.

Source: https://oeis.org/A125606
Credit: @Solfanbtc

A125605 is the triangle `T(n, k)` (`0 ≤ k ≤ n`) with `T(0, 0) = 1` and
`T(n, k) = (T(n-1, k-1) + T(n-1, k)) / gcd(T(n-1, k-1), T(n-1, k))`, entries outside the triangle
being `0` (so the edges are `1`, as `(0 + x) / gcd(0, x) = 1`; `T` below is `0` outside). `a(n)` is
the sum of row `n`. Checked with python: this reproduces every term of %S, %T, %U (`a(0..39)`);
for comparison `a(1000)^(1/1000) ≈ 1.560` and `a(1000)/a(999) ≈ 1.398`.

Conjectures (Franklin T. Adams-Watters, in the entry): `a(n)` behaves like `u^n` with
`u = 2 ζ(3) / ζ(2) = 1.4615…`; in increasing order of strength (2 and 3 "very speculative"):
1. `a(n)^(1/n) → u`;
2. `a(n+1) / a(n) → u`;
3. `a(n) = c u^n + o(u^n)` for some `c`, read with `c > 0` (as needed for it to be the strongest).
All three are stated, as a conjunction. `ζ(s) = Σ_{m ≥ 1} 1/m^s`.
-/

namespace OMA.S_oeis_a125606

open Filter Topology

/-- The triangle A125605 (`0` outside `0 ≤ k ≤ n`). -/
def T : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, 0 => (0 + T n 0) / Nat.gcd 0 (T n 0)
  | n + 1, k + 1 => (T n k + T n (k + 1)) / Nat.gcd (T n k) (T n (k + 1))

/-- A125606: row sums of A125605. -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), T n k

/-- `ζ(s)` for real `s > 1`, as the series `Σ_{m ≥ 1} 1/m^s`. -/
noncomputable def zeta (s : ℕ) : ℝ := ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ s

/-- `u = 2 ζ(3) / ζ(2)`. -/
noncomputable def u : ℝ := 2 * zeta 3 / zeta 2

/-- The three conjectures on the growth of A125606. -/
theorem main :
    Tendsto (fun n : ℕ => (a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 u) ∧
    Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / a n) atTop (𝓝 u) ∧
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => (a n : ℝ) / u ^ n) atTop (𝓝 c) := by
  sorry

end OMA.S_oeis_a125606
