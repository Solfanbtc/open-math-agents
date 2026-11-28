import Mathlib

/-!
# A117831: Let Sn be the infinite sequence formed by starting with n and repeatedly reversing the digits and adding 4 to get the next term. Sequence gives number of steps for S_n to reach a cycle, or -1 if no cycle is ever reached.

Source: https://oeis.org/A117831
Credit: @Solfanbtc

`f(x) = rev(x) + 4`, where `rev` reverses the decimal digits (leading zeros are dropped, e.g.
`rev(10) = 1`). `S_n` is the orbit `n, f(n), f(f(n)), ...`, and A117831(n) (offset 1) is the
number of steps before the orbit enters a cycle: 1, 1, 40, 7, 0, 0, ... (python3 reproduces the
87 listed terms).

Conjecture (in the entry): `S_n` always reaches a cycle, i.e. every orbit is eventually periodic:
for every `n ≥ 1` there are `i < j` with `f^i(n) = f^j(n)`. python3: true for `n ≤ 10^5`.
-/

namespace OMA.S_oeis_a117831

/-- Reverse the digits and add 4. -/
def f (x : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 x).reverse + 4

/-- Conjecture: every orbit of `f` starting at `n ≥ 1` is eventually periodic. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ i j : ℕ, i < j ∧ f^[i] n = f^[j] n := by
  sorry

end OMA.S_oeis_a117831
