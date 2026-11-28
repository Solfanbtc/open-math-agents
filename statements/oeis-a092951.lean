import Mathlib

/-!
# A092951: Beginning with n, add the next number, subtract the previous number, and so on; then a(n) is the largest prime arising in this process, or 0 if no prime is reached in 2n-1 steps: a(n) is the largest occurring prime in the sum n + (n+1) - (n-1) + (n+2) - (n-2) + (n+3) - (n-3) + ... +- 1 occurring at any stage.

Source: https://oeis.org/A092951
Credit: @Solfanbtc

The numbers arising for `n` are the `2n - 1` partial sums of
`n + (n+1) - (n-1) + (n+2) - (n-2) + ⋯ + (2n-1) - 1`, e.g. for `n = 5`:
`5, 11, 7, 14, 11, 19, 17, 26, 25` (so `a(5) = 19`). `a(n)` is the largest prime among them,
or `0` if there is none.

Conjecture (OEIS entry): no term is zero, i.e. some partial sum is prime.

Formalization: stated for `n ≥ 2`. For `n = 1` the process as described has the single value
`1` (no prime), yet the entry lists `a(1) = 3` (from `1 + 2`), so the first term follows a
different convention and is nonzero by the data; the minimal faithful reading is the claim for
all `n ≥ 2`.
Checked with `#eval`: the largest prime among `values n` reproduces `a(2..45)` of the data.
-/

namespace OMA.S_oeis_a092951

/-- The summands `n, +(n+1), -(n-1), +(n+2), -(n-2), …, +(2n-1), -1`. -/
def summands (n : ℕ) : List ℤ :=
  (n : ℤ) :: (List.range (n - 1)).flatMap
    (fun i => [(n : ℤ) + (i + 1), -((n : ℤ) - (i + 1))])

/-- The `2n - 1` numbers arising: the partial sums of the summands. -/
def values (n : ℕ) : List ℤ := ((summands n).scanl (· + ·) 0).tail

/-- No term of A092951 is zero: for every `n ≥ 2` some number arising is prime. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∃ v ∈ values n, ∃ p : ℕ, p.Prime ∧ (p : ℤ) = v := by
  sorry

end OMA.S_oeis_a092951
