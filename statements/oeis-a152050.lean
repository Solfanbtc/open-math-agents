import Mathlib

/-!
# A152050: Smallest lower twin prime tp such that p + tp + 1 is prime. p ranges over the prime numbers.

Source: https://oeis.org/A152050
Credit: @Solfanbtc

`a(n)` is the smallest lower twin prime `L` (`L` and `L + 2` prime) such that `p + L + 1` is prime,
where `p` runs over the odd primes 3, 5, 7, 11, ... (the example calls 29 "the 9th odd prime").
Data: 3, 5, 3, 5, 3, 5, 3, 5, 11, 5, ...

Conjecture (C. Hilliard, OEIS A152050): "For all primes `p ≤ n` there is always a lower twin prime
`L` less than `n` such that `p + L + 1` is prime."
Minimal fixes, needed because the literal statement fails at trivial values:
* `p` is odd, as in the sequence (for `p = 2`, `p + L + 1 = L + 3` is even and `> 2`);
* `L ≤ n` instead of `L < n`: for `p = n = 3` the only candidate is `L = 3`, and for `p = n = 5`
  the least admissible `L` is 5 (`5 + 3 + 1 = 9`); these are the only failures of the strict
  version among `p ≤ 2·10^6` (python3), and with `L ≤ n` the claim holds for all odd primes
  `p < 2·10^6` (indeed the least admissible `L` never exceeds `p`, and is at most 1787 there).
-/

namespace OMA.S_oeis_a152050

/-- Hilliard's conjecture (with the fixes above). -/
theorem main : ∀ n p : ℕ, p.Prime → p ≠ 2 → p ≤ n →
    ∃ L : ℕ, L.Prime ∧ (L + 2).Prime ∧ L ≤ n ∧ (p + L + 1).Prime := by
  sorry

end OMA.S_oeis_a152050
