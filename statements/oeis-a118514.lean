import Mathlib

/-!
# A118514: Define sequence Sn by: initial term = n, reverse digits and add 2 to get next term. It is conjectured that Sn always reaches a cycle.

Source: https://oeis.org/A118514
Credit: @Solfanbtc

`f(x) = R(x) + 2`, where `R(x)` reverses the decimal digits of `x` (leading zeros dropped;
`R(x) = Nat.ofDigits 10 (Nat.digits 10 x).reverse`). `S_n` is `n, f(n), f(f(n)), …`, and `a(n)`
is the number of steps for `S_n` to reach a cycle. Checked with python: this reproduces every term
of %S.

Conjectures (in the entry), stated in `main`:
1. `S_n` always reaches a cycle (eventually periodic), for every `n ≥ 1`;
2. (Klaus Brockhaus) there are cycles of increasing length with 8-, 10-, 12-, … digit components;
   made precise by Michael S. Branicky's patterns, verified for `n = 4, 6, …, 16` and stated to
   continue: for every even `n ≥ 4`, `10^(n-1) + 57` lies on a cycle of length `10^(n/2) - 55`
   and is its least element, and for `k = 0, …, 21`, `10^(n-1) + 13 + 2k` lies on a cycle of
   length `2 (10^(n/2) - 55)` and is its least element. (Python: checked for `n = 4, 6, 8`.)
   This gives, for each even `n ≥ 4`, cycles whose lengths grow with `n`; Branicky's form is
   stated. `IsLeastOnCycle x L`: `f^[L] x = x`, `f^[j] x ≠ x` for `0 < j < L`, and
   `x ≤ f^[j] x` for all `j`.
-/

namespace OMA.S_oeis_a118514

/-- Reverse the decimal digits and add `2`. -/
def f (x : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 x).reverse + 2

/-- `x` lies on a cycle of `f` of length exactly `L` and is its least element. -/
def IsLeastOnCycle (x L : ℕ) : Prop :=
  0 < L ∧ f^[L] x = x ∧ (∀ j, 0 < j → j < L → f^[j] x ≠ x) ∧ ∀ j, x ≤ f^[j] x

/-- Every trajectory reaches a cycle, and Branicky's cycle patterns hold for every even `n ≥ 4`. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → ∃ k p : ℕ, 0 < p ∧ f^[k + p] n = f^[k] n) ∧
    ∀ n : ℕ, 4 ≤ n → Even n →
      IsLeastOnCycle (10 ^ (n - 1) + 57) (10 ^ (n / 2) - 55) ∧
      ∀ k : ℕ, k < 22 → IsLeastOnCycle (10 ^ (n - 1) + 13 + 2 * k) (2 * (10 ^ (n / 2) - 55)) := by
  sorry

end OMA.S_oeis_a118514
