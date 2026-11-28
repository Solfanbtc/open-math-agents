import Mathlib

/-!
# A130651: 1/16 the number of permutations of 0..n having exactly 3 maxima.

Source: https://oeis.org/A130651
Credit: @Solfanbtc

A maximum of a permutation `p` of `0..n` (positions `0..n`) is a position `i` whose value is larger
than the values at the neighbouring positions that exist (`i = 0` and `i = n` have one neighbour;
endpoints count). `a(n)` is `1/16` of the number of permutations of `0..n` (`Equiv.Perm (Fin (n+1))`)
with exactly 3 maxima. Checked with python (all permutations, `n ≤ 9`): with endpoints counted
this reproduces `a(0..9)` of %S (counting only interior peaks does not).

Conjecture (Vaclav Kotesovec, 2012, in the entry): `a(n) = 2^(n-8) (3^(n+1) - 2^(n+2) n + 2n² - 3)`
(python: agrees with every term of %S, %T, %U, `a(0..19)`). Stated without the factor `1/16` and
without negative powers of 2: `16 · #{permutations with 3 maxima} = 2^n (3^(n+1) - 2^(n+2) n +
2n² - 3)`.
-/

namespace OMA.S_oeis_a130651

/-- Position `i` is a maximum of `p` (endpoints compared with their single neighbour). -/
def IsMax {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) : Prop :=
  (∀ j : Fin (n + 1), (j : ℕ) + 1 = i → p j < p i) ∧
    (∀ j : Fin (n + 1), (i : ℕ) + 1 = j → p j < p i)

/-- The number of permutations of `0..n` with exactly 3 maxima (`16 a(n)`). -/
noncomputable def count (n : ℕ) : ℕ :=
  {p : Equiv.Perm (Fin (n + 1)) | {i | IsMax p i}.ncard = 3}.ncard

/-- Kotesovec's formula. -/
theorem main : ∀ n : ℕ,
    16 * (count n : ℤ) = 2 ^ n * (3 ^ (n + 1) - 2 ^ (n + 2) * n + 2 * n ^ 2 - 3) := by
  sorry

end OMA.S_oeis_a130651
