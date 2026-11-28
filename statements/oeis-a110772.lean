import Mathlib

/-!
# A110772: Beginning with 2, least number not occurring earlier such that every partial concatenation is prime.

Source: https://oeis.org/A110772
Credit: @Solfanbtc

`a(1) = 2`, and `a(n+1)` is the least positive integer `m` not among `a(1), ..., a(n)` such
that the decimal concatenation `a(1) a(2) ... a(n) m` is prime (as in the Maple and Mathematica
programs of the entry, which search `m = 1, 2, 3, ...`). With `V` the value of the
concatenation so far, appending `m` gives `V * 10^(number of digits of m) + m`. Such an `m`
always exists: for `k` large, the interval `[V 10^k, (V+1) 10^k)` contains primes, by the prime
number theorem. The definition uses `sInf`.

Conjecture (entry comment): every odd number not divisible by 5 is a member. (Every term after
the first is odd and not divisible by 5, since the concatenation is a prime greater than 5.)
-/

namespace OMA.S_oeis_a110772

/-- Append the next term to the state `(terms so far, value of their concatenation)`. -/
noncomputable def step (st : List ℕ × ℕ) : List ℕ × ℕ :=
  let m := sInf {m : ℕ | 0 < m ∧ m ∉ st.1 ∧ (st.2 * 10 ^ (Nat.digits 10 m).length + m).Prime}
  (m :: st.1, st.2 * 10 ^ (Nat.digits 10 m).length + m)

/-- `state n` holds the terms `a(n+1), ..., a(1)` and the value of their concatenation. -/
noncomputable def state : ℕ → List ℕ × ℕ
  | 0 => ([2], 2)
  | n + 1 => step (state n)

/-- Conjecture: every odd positive integer not divisible by 5 occurs in A110772. -/
theorem main : ∀ m : ℕ, Odd m → ¬ 5 ∣ m → ∃ n : ℕ, m ∈ (state n).1 := by
  sorry

end OMA.S_oeis_a110772
