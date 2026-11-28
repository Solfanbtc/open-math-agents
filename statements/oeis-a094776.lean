import Mathlib

/-!
# A094776: a(n) = largest k such that the decimal representation of 2^k does not contain the digit n.

Source: https://oeis.org/A094776
Credit: @Solfanbtc

The entry says its values are only conjectural: for each digit `n ≤ 9`, the largest `k` such
that the decimal expansion of `2^k` does not contain the digit `n` is the `n`-th term of
%S: `86, 91, 168, 153, 107, 71, 93, 71, 78, 108` (offset 0). For `n = 0` this is the
86 conjecture (also A007377).

M. F. Hasler (comment, Feb 10 2023) extends the definition to every index `n`: the largest `k`
such that the decimal string of `n` does not occur as a substring of the decimal string of `2^k`,
and conjectures that for `n = 10, 11, ..., 18` the values are
`2000, 3020, 1942, 1465, 1859, 2507, 1950, 1849, 1850`.

Both conjectures are stated (as a conjunction). The digit condition is written as
membership in `Nat.digits 10 (2^k)`. The substring condition is written as an infix
relation between the base-10 digit lists. `Nat.digits` is little-endian, and a list is an infix
of another exactly when the reversed lists are, so this is the same as a substring of the usual
decimal strings. (The infix form is used only for `n ≥ 10`, since `Nat.digits 10 0 = []`.)
A python check up to `k = 20000` gives exactly these values.
-/

namespace OMA.S_oeis_a094776

/-- The terms of A094776, `a(0), ..., a(9)`. -/
def a : List ℕ := [86, 91, 168, 153, 107, 71, 93, 71, 78, 108]

/-- Hasler's conjectured values for `n = 10, ..., 18`. -/
def ext : List ℕ := [2000, 3020, 1942, 1465, 1859, 2507, 1950, 1849, 1850]

/-- Conjecture: for each digit `n ≤ 9`, `a(n)` is the largest `k` such that `2^k` has no decimal
digit `n`; and for `10 ≤ n ≤ 18`, Hasler's value is the largest `k` such that the decimal string
of `n` is not a substring of the decimal string of `2^k`. -/
theorem main :
    (∀ n : ℕ, (h : n < 10) →
      IsGreatest {k : ℕ | n ∉ Nat.digits 10 (2 ^ k)} (a[n]'(by simpa [a] using h))) ∧
    (∀ i : ℕ, (h : i < 9) →
      IsGreatest {k : ℕ | ¬ (Nat.digits 10 (10 + i) <:+: Nat.digits 10 (2 ^ k))}
        (ext[i]'(by simpa [ext] using h))) := by
  sorry

end OMA.S_oeis_a094776
