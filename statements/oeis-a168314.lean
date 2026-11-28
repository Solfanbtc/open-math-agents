import Mathlib

/-!
# A168314: Eigensequence of triangle A168313.

Source: https://oeis.org/A168314 (Gary W. Adamson; OEIS Foundation, CC BY-SA 4.0).
A168313: the triangle with rows 1; 0, 1; 0, 2, 1; 0, 0, 2, 1; 0, 0, 2, 2, 1; ..., i.e. A101688
with its 1's replaced by 2's except on the rightmost diagonal.
Credit: @Solfanbtc

Conjecture (OEIS): a(n)/a(n-1) converges to 1 + sqrt(2). E.g.: a(19)/a(18) = 2653699/1099137 =
2.4143478....

Formalization notes.
* Triangle A168313, rows r ≥ 0, columns 0 ≤ c ≤ r: T(r, r) = 1, T(r, c) = 2 for
  ⌈r/2⌉ ≤ c < r, and T(r, c) = 0 otherwise (this reproduces the rows in the entry's example and
  its data 1,0,1,0,2,1,0,0,2,1,...).
* The eigensequence (fixed column of the limit of powers of the shifted triangle) satisfies
  b(0) = 1 and b(n) = Σ_{k=1..n} T(n, k) b(k-1) for n ≥ 1, and b(n) = A168314(n+1) (offset 1).
  This recurrence reproduces all 32 listed terms (python).
* The conjecture: b(n+1)/b(n) → 1 + √2 (this is a(n)/a(n-1) with a shifted index).
* Python: b(199)/b(198) agrees with 1 + √2 to double precision.
-/

namespace OMA.S_oeis_a168314

open Filter Topology

/-- Triangle A168313. -/
def T (r c : ℕ) : ℕ := if c = r then 1 else if (r + 1) / 2 ≤ c ∧ c < r then 2 else 0

/-- `b n` = A168314(n+1). -/
def b : ℕ → ℕ
  | 0 => 1
  | n + 1 => ∑ k : Fin (n + 1), T (n + 1) (k.val + 1) * b k.val

theorem main :
    Tendsto (fun n : ℕ => (b (n + 1) : ℝ) / (b n : ℝ)) atTop (𝓝 (1 + Real.sqrt 2)) := by
  sorry

end OMA.S_oeis_a168314
