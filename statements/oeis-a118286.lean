import Mathlib

/-!
# A118286: Numbers n such that n == 0 (mod 4) or n == 2 (mod 12).

Source: https://oeis.org/A118286
Credit: @Solfanbtc

For `s ≥ 3`, the `s`-gonal numbers are `P_s(k) = ((s-2) k^2 - (s-4) k)/2` for `k ≥ 0` (including
`P_s(0) = 0`, as needed for "every number is a sum of three triangular numbers"), and the
generalized `s`-gonal numbers are the same values for all `k ∈ ℤ`. A118278(s) and A118282(s) are
the (conjectured) largest numbers that are not a sum of three `s`-gonal, resp. three generalized
`s`-gonal, numbers, or -1 when infinitely many numbers are not such sums.

Conjecture (in the entry): except for 2, the terms of A118286 (`s ≡ 0 (mod 4)` or
`s ≡ 2 (mod 12)`) are exactly the `s` with A118278(s) = -1 and A118282(s) = -1, i.e. the `s`
for which infinitely many numbers are not sums of three `s`-gonal numbers, or of three generalized
`s`-gonal numbers. `main` states this for all `s ≥ 3` and both kinds of polygonal numbers.
python3 (sanity checks against the data of A118278 and A118282): the largest number below 60000
that is not a sum of three pentagonal numbers is 33066, and below 30000 not a sum of three
generalized heptagonal numbers is 307, as listed; for generalized 14-gonal numbers, non-sums keep
appearing (the largest below 60000 is 57967).
-/

namespace OMA.S_oeis_a118286

/-- `m` is a sum of three `s`-gonal numbers `P_s(k)`, `k ≥ 0`. -/
def IsSum3 (s m : ℕ) : Prop :=
  ∃ a b c : ℕ, (m : ℤ) = (((s : ℤ) - 2) * a ^ 2 - ((s : ℤ) - 4) * a) / 2 +
    (((s : ℤ) - 2) * b ^ 2 - ((s : ℤ) - 4) * b) / 2 + (((s : ℤ) - 2) * c ^ 2 - ((s : ℤ) - 4) * c) / 2

/-- `m` is a sum of three generalized `s`-gonal numbers `P_s(k)`, `k ∈ ℤ`. -/
def IsSum3Gen (s m : ℕ) : Prop :=
  ∃ a b c : ℤ, (m : ℤ) = (((s : ℤ) - 2) * a ^ 2 - ((s : ℤ) - 4) * a) / 2 +
    (((s : ℤ) - 2) * b ^ 2 - ((s : ℤ) - 4) * b) / 2 + (((s : ℤ) - 2) * c ^ 2 - ((s : ℤ) - 4) * c) / 2

/-- Conjecture: for `s ≥ 3`, infinitely many numbers are not sums of three `s`-gonal numbers,
and infinitely many are not sums of three generalized `s`-gonal numbers, exactly when
`s ≡ 0 (mod 4)` or `s ≡ 2 (mod 12)`. -/
theorem main : ∀ s : ℕ, 3 ≤ s →
    (({m : ℕ | ¬ IsSum3 s m}.Infinite ↔ (s % 4 = 0 ∨ s % 12 = 2)) ∧
     ({m : ℕ | ¬ IsSum3Gen s m}.Infinite ↔ (s % 4 = 0 ∨ s % 12 = 2))) := by
  sorry

end OMA.S_oeis_a118286
