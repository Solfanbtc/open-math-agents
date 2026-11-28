import Mathlib

/-!
# A119451: Let Sn be the infinite sequence formed by starting with n and repeatedly reversing the digits and adding 16 to get the next term.

Source: https://oeis.org/A119451
Credit: @Solfanbtc

`f(x) = R(x) + 16`, where `R(x)` reverses the decimal digits of `x` (leading zeros dropped, e.g.
`R(120) = 21`); `R(x) = Nat.ofDigits 10 (Nat.digits 10 x).reverse`, since `Nat.digits` lists the
digits least significant first. `S_n` is `n, f(n), f(f(n)), …`, and `a(n)` is the number of steps
for `S_n` to reach a cycle, or `-1` if no cycle is ever reached.
Checked with python: this reproduces every term of %S, %T, %U (`a(1..53)`).

Conjecture (in the entry): `S_n` always reaches a cycle, i.e. for every `n ≥ 1` the trajectory
of `n` under `f` is eventually periodic.
-/

namespace OMA.S_oeis_a119451

/-- Reverse the decimal digits and add `16`. -/
def f (x : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 x).reverse + 16

/-- Every trajectory reaches a cycle. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k p : ℕ, 0 < p ∧ f^[k + p] n = f^[k] n := by
  sorry

end OMA.S_oeis_a119451
