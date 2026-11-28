import Mathlib

/-!
# A145376: If T(n)>=n is the nearest triangular number to n and pn is the n-th prime, then a(n) is the least prime such that T(a(n)*pn)-a(n)p

Source: https://oeis.org/A145376
Credit: @Solfanbtc

`T(m)` is the least triangular number `≥ m`, `p_n` the n-th prime (`p_1 = 2`), and `a(n)`
(offset 1) is the least prime `q` such that `T(q p_n) - q p_n` is a triangular number.
Triangular numbers are `k(k+1)/2`, `k ≥ 0`, including `0` (needed for the data: `a(1) = 3`
because `3 · 2 = 6` is triangular, giving `T(6) - 6 = 0`).

Conjecture (V. Shevelev, OEIS A145376; checked for 10000 terms by C. R. Greathouse IV):
for `n ≥ 2` the sequence is nondecreasing.
Formalization: we do not assume that `a(n)` always exists. Writing `Good n q` for "`q` is a prime
with `T(q p_n) - q p_n` triangular", the claim `a(n) ≤ a(n+1)` says exactly: for every good `q`
for `n + 1` there is a good `r ≤ q` for `n`. (This equals `a(n) ≤ a(n+1)` whenever `a(n+1)`
exists, and makes no claim otherwise.)
Checked with python3: these definitions reproduce all 64 listed terms, and the sequence is
nondecreasing for `2 ≤ n ≤ 2000`.
-/

namespace OMA.S_oeis_a145376

/-- `t` is a triangular number `k(k+1)/2` (`k ≥ 0`). -/
def IsTri (t : ℕ) : Prop := ∃ k : ℕ, t = k * (k + 1) / 2

/-- `T(m)`: the least triangular number `≥ m`. -/
noncomputable def T (m : ℕ) : ℕ := sInf {t | IsTri t ∧ m ≤ t}

/-- The `n`-th prime, 1-indexed. -/
noncomputable def p (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- `q` is admissible for `n`: `q` is prime and `T(q p_n) - q p_n` is triangular. -/
def Good (n q : ℕ) : Prop := q.Prime ∧ IsTri (T (q * p n) - q * p n)

/-- Conjecture: `a(n) ≤ a(n+1)` for `n ≥ 2`, where `a(n)` is the least admissible prime. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∀ q : ℕ, Good (n + 1) q → ∃ r : ℕ, Good n r ∧ r ≤ q := by
  sorry

end OMA.S_oeis_a145376
