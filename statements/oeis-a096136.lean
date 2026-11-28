import Mathlib

/-!
# A096136: Concatenation of the terms of the n-th row in A096135, divided by n.

Source: https://oeis.org/A096136
Credit: @Solfanbtc

Row `n` of A096135 is the permutation of the `n` numbers `T(n-1)+1, …, T(n)` (`T(k) = k(k+1)/2`)
whose decimal concatenation is the smallest multiple of `n`, or zeros if no permutation gives a
multiple of `n`; `a(n)` is that concatenation divided by `n` (so `a(n) = 0` exactly when there is
no such permutation). Example: `a(4) = 79108 / 4 = 19777`.
Checked with python (all permutations, `n ≤ 8`): this reproduces `a(1..8)` of %S.

Conjecture (in the entry, and in A096135): no term is zero, i.e. for every `n ≥ 1` some ordering
of `T(n-1)+1, …, T(n)` concatenates to a multiple of `n`. `concat` writes the decimal expansions
of a list of numbers one after another.
-/

namespace OMA.S_oeis_a096136

/-- Decimal concatenation of a list of natural numbers. -/
def concat (l : List ℕ) : ℕ := l.foldl (fun acc m => acc * 10 ^ (Nat.digits 10 m).length + m) 0

/-- For every `n ≥ 1`, some permutation of `T(n-1)+1, …, T(n)` concatenates to a multiple
of `n`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ σ : Equiv.Perm (Fin n),
    n ∣ concat (List.ofFn fun i : Fin n => n * (n - 1) / 2 + 1 + (σ i : ℕ)) := by
  sorry

end OMA.S_oeis_a096136
