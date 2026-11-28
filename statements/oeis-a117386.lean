import Mathlib

/-!
# A117386: Positive integers, each occurring twice in the sequence, such that a(n) = a(k) when n+k = 6*a(n), starting with a(1)=1 and filling the next vacant position with the smallest unused number.

Source: https://oeis.org/A117386
Credit: @Solfanbtc

Construction (the entry's PARI program): positions `k = 1, 2, 3, ...` are visited in order with a
counter `m` starting at 1; if position `k` is still vacant, it receives `m`, position `6m - k`
also receives `m` (so that `a(6 a(n) - n) = a(n)`), and `m` increases by 1. Data:
1, 2, 3, 4, 1, 5, 6, 7, 8, 2, ... (python3 reproduces the 76 listed terms; up to `k = 3·10^6`
the second position `6m - k` is always beyond `k` and still vacant, and `#eval` of the definition
below gives the first 30 terms of the data).

Conjecture (P. D. Hanna, in the entry): `liminf a(n)/n = (3 - √3)/6` and
`limsup a(n)/n = (3 + √3)/6`. (`0 < a(n) ≤ n`, so `a(n)/n` is bounded and these are ordinary
real liminf/limsup.) python3: `min` and `max` of `a(n)/n` over `[10^6, 3·10^6)` are
0.2113246 and 0.7886762, against `(3 ∓ √3)/6 = 0.2113249, 0.7886751`.
-/

namespace OMA.S_oeis_a117386

open Filter

/-- The filling process after visiting positions `1, ..., k`: the array (0 = vacant) and the
next unused value `m`. -/
def state : ℕ → (ℕ → ℕ) × ℕ
  | 0 => (fun _ => 0, 1)
  | k + 1 =>
    let s := state k
    if s.1 (k + 1) = 0 then
      (Function.update (Function.update s.1 (k + 1) s.2) (6 * s.2 - (k + 1)) s.2, s.2 + 1)
    else s

/-- A117386(n), `n ≥ 1`. -/
def a (n : ℕ) : ℕ := (state n).1 n

/-- Hanna's conjecture on the liminf and limsup of `a(n)/n`. -/
theorem main :
    liminf (fun n : ℕ => (a n : ℝ) / n) atTop = (3 - Real.sqrt 3) / 6 ∧
    limsup (fun n : ℕ => (a n : ℝ) / n) atTop = (3 + Real.sqrt 3) / 6 := by
  sorry

end OMA.S_oeis_a117386
