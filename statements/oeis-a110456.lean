import Mathlib

/-!
# A110456: Largest prime obtained by concatenation of parts of a distinct partition of n. 0 if no such number exist.

Source: https://oeis.org/A110456
Credit: @Solfanbtc

`a(n)` (offset 1) is the largest prime obtained by concatenating, in some order, the decimal
representations of the parts of a partition of `n` into distinct parts, or 0 if no such prime
exists: 0, 2, 3, 31, 41, 0, 421, ... (e.g. `a(10) = 4231` from the parts 4, 2, 3, 1). A
partition into distinct parts written in some order is a duplicate-free list of positive
integers with sum `n`.

Conjecture (in the entry): `a(n) = 0` only for `n = 1`, or `n ≡ 0 (mod 3)` with `n > 3`. The
"if" direction is elementary (for `n ≡ 0 (mod 3)` every concatenation has digit sum `≡ n`, so it
is divisible by 3; for `n = 1` the only concatenation is 1); `main` states the equivalence:
for `n ≥ 1`, a prime concatenation exists iff neither `n = 1` nor (`3 ∣ n` and `n > 3`). The
listed data (to `n = 44`, computed by M. S. Branicky) agrees.
-/

namespace OMA.S_oeis_a110456

/-- The decimal concatenation of a list of numbers, in order. -/
def cat (l : List ℕ) : ℕ :=
  l.foldl (fun acc p => acc * 10 ^ (Nat.digits 10 p).length + p) 0

/-- Conjecture: `a(n) ≠ 0` exactly when `n ≠ 1` and not (`3 ∣ n` and `n > 3`). -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    ((∃ l : List ℕ, l.Nodup ∧ (∀ x ∈ l, 0 < x) ∧ l.sum = n ∧ (cat l).Prime) ↔
      ¬ (n = 1 ∨ (3 ∣ n ∧ 3 < n))) := by
  sorry

end OMA.S_oeis_a110456
