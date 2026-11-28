import Mathlib

/-!
# A118739: Let Ln be the infinite sequence formed by starting with 1 and repeatedly placing the first digit at the end of the number and adding n to get the next term.

Source: https://oeis.org/A118739
Credit: @Solfanbtc

`f_n(t) = 10 (t mod D) + ⌊t / D⌋ + n` with `D = 10^⌊log₁₀ t⌋` (move the leading decimal digit to
the end, then add `n`; e.g. `104 ↦ 41 + n`). `L_n` is `1, f_n(1), f_n(f_n(1)), …`, and `a(n)` is
the length of the cycle it reaches: the least `p > 0` with `f_n^[k+p](1) = f_n^[k](1)` for some
`k`. Checked with python: this reproduces every term of %S, %T, %U (`a(1..82)`).

The entry's first conjecture, that `L_n` always reaches a cycle, is proved there (Robert Israel,
2017: the sequence stays below `10^(d+1) + 10^d`, `d` the number of digits of `n`), so it is
not stated. The entry also records these empirical formulas (Robert Israel, 2017), stated in
`main` (checked with python for `k ≤ 5`):
* `a(10^k) = 9(k+1)`, `a(2·10^k) = 9(k+1)²` and `a(2·10^k - 1) = 9(k+1)`, for `k ≥ 0`;
* `a(10^k + 1) = 9(k+1)` for `k ≥ 2`;
* `a(2·10^k + 1) = 3(k+2)` for `k ≥ 1`.
-/

namespace OMA.S_oeis_a118739

/-- Move the leading digit of `t` to the end and add `n`. -/
def f (n t : ℕ) : ℕ := 10 * (t % 10 ^ Nat.log 10 t) + t / 10 ^ Nat.log 10 t + n

/-- `a(n)`: the length of the cycle reached by `L_n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {p : ℕ | 0 < p ∧ ∃ k : ℕ, (f n)^[k + p] 1 = (f n)^[k] 1}

/-- Israel's empirical formulas for A118739. -/
theorem main :
    (∀ k : ℕ, a (10 ^ k) = 9 * (k + 1)) ∧
    (∀ k : ℕ, a (2 * 10 ^ k) = 9 * (k + 1) ^ 2) ∧
    (∀ k : ℕ, a (2 * 10 ^ k - 1) = 9 * (k + 1)) ∧
    (∀ k : ℕ, 2 ≤ k → a (10 ^ k + 1) = 9 * (k + 1)) ∧
    (∀ k : ℕ, 1 ≤ k → a (2 * 10 ^ k + 1) = 3 * (k + 2)) := by
  sorry

end OMA.S_oeis_a118739
