import Mathlib

/-!
# A359143: The sum-and-erase sequence starting at 11: a(0) = 11; for n>=1, let m = a(n-1), and if m < 0, change m to an improper decimal "number" by replacing the minus sign by a single leading zero; then a(n) = A359142(m).

Source: https://oeis.org/A359143
Credit: @Solfanbtc

Claim (entry comment): every starting number eventually enters a cycle or reaches 0.

The map (A359142, extended to improper numbers as in its comments). A state is a decimal digit
string w (most significant digit first), where a negative value -x is written as 0 followed by the
digits of x ("replacing the minus sign by a single leading zero"). Let s be the digit sum of w and
t = w followed by the decimal digits of s. If the leading digit of t occurs among the digits of s,
u is t with every copy of that digit deleted; otherwise u = t. If u has only zero digits (or is
empty), the result is 0 and the trajectory stops. If u starts with 0, its leading zeros are
deleted and the result is negative, i.e. the state 0 followed by the rest. Otherwise the result
is u. A python check reproduces the listed terms of A359142 (n = 1..23), the 10 listed terms of
A359143, and the entry's examples 109 → -90, 073 → 731, 074 → -7411.

Statement: for every starting number n ≥ 1, the trajectory from the digits of n either reaches 0
or is eventually periodic (some state recurs). Reaching a cycle is the same as a recurring state.
-/

namespace OMA.S_oeis_a359143

/-- One sum-and-erase step; `none` is the value 0 (the trajectory stops). -/
def step (w : List ℕ) : Option (List ℕ) :=
  let sd := (Nat.digits 10 w.sum).reverse
  let t := w ++ sd
  let d := t.headD 0
  let u := if d ∈ sd then t.filter (· ≠ d) else t
  if u.all (· = 0) then none
  else if u.headD 0 = 0 then some (0 :: u.dropWhile (· = 0))
  else some u

/-- The trajectory from the digit string of `n`: state after `k` steps. -/
def traj (n : ℕ) : ℕ → Option (List ℕ)
  | 0 => some (Nat.digits 10 n).reverse
  | k + 1 => (traj n k).bind step

theorem main : ∀ n : ℕ, 1 ≤ n →
    (∃ k, traj n k = none) ∨ ∃ k p : ℕ, 0 < p ∧ traj n (k + p) = traj n k := by
  sorry

end OMA.S_oeis_a359143
