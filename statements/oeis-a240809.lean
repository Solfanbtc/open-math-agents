import Mathlib

/-!
# A240809: a(n) = n for 1 <= n <= 4; thereafter a(n) = a(n - a(n-2)) + a(n - a(n-4)).

Source: https://oeis.org/A240809 (OEIS Foundation, CC BY-SA 4.0).
Credit: @Solfanbtc

Conjecture (OEIS): the sequence is infinite.

Formalization notes.
* As for other meta-Fibonacci recurrences, "infinite" means that the recurrence never breaks
  down: for every n ≥ 5 the indices n - a(n-2) and n - a(n-4) are ≥ 1 (they are always < n, the
  terms being positive), so a(n) is defined for all n ≥ 1.
* Equivalently, there is a sequence a (on indices n ≥ 1; `a 0` is unused) with a(n) = n for
  1 ≤ n ≤ 4 such that for every n ≥ 5, a(n-2) < n, a(n-4) < n and
  a(n) = a(n - a(n-2)) + a(n - a(n-4)). Such a sequence is unique when it exists (strong
  induction), and it is A240809.
* A python computation finds the recurrence defined for all n ≤ 10^6 and reproduces the 26
  listed terms.
-/

namespace OMA.S_oeis_a240809

theorem main : ∃ a : ℕ → ℕ, (∀ n, 1 ≤ n → n ≤ 4 → a n = n) ∧
    ∀ n, 5 ≤ n → a (n - 2) < n ∧ a (n - 4) < n ∧
      a n = a (n - a (n - 2)) + a (n - a (n - 4)) := by
  sorry

end OMA.S_oeis_a240809
