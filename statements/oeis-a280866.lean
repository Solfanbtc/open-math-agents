import Mathlib

/-!
# A280866: Lexicographically earliest sequence of distinct terms such that, for any prime p, any run of consecutive multiples of p has at least length 2.

Source: https://oeis.org/A280866 (Rémy Sigrist; OEIS Foundation, CC BY-SA 4.0).
Credit: @Solfanbtc

Conjecture (OEIS): the sequence is a permutation of the natural numbers.

Status: the entry contains a proof sketch by N. J. A. Sloane (Jan 14 2017, edited May 08 2024),
"Theorem: This is a permutation of the natural numbers", so the claim is believed proved
informally. It is stated faithfully here.

Formalization notes.
* Equivalent condition (OEIS): each multiple of a prime p has at least one neighbor that is also
  a multiple of p. Hence a(n) must be divisible by every prime that divides a(n-1) but not
  a(n-2) (the "required" primes of the entry's example). This constraint can always be met by
  some unused number, and the new primes of a(n) can always be served by a(n+1), so the
  lexicographically earliest sequence is the greedy one: a(1) = 1 and a(n) is the least
  positive integer, not used before, divisible by every prime dividing a(n-1) and not a(n-2).
  (For n = 2 there are no required primes, since a(1) = 1.) This is David James Sycamore's
  alternative definition (least novel multiple of rad(a(n-2) a(n-1))/rad(a(n-2))).
* The sequence is given by this specification (offset 1), which determines it uniquely.
  "Permutation of the natural numbers" means that n ↦ a(n), n ≥ 1, is a bijection onto the
  positive integers.
* Python: the greedy rule reproduces the 26 listed terms and the example's a(42) = 50, and the
  first 5000 terms contain every integer below 2591.
-/

namespace OMA.S_oeis_a280866

/-- The specification of A280866. -/
def IsA280866 (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ ∀ n, 2 ≤ n →
    0 < a n ∧ (∀ m, 1 ≤ m → m < n → a m ≠ a n) ∧
    (∀ p, p.Prime → p ∣ a (n - 1) → (n = 2 ∨ ¬ p ∣ a (n - 2)) → p ∣ a n) ∧
    ∀ k, 0 < k → k < a n → (∀ m, 1 ≤ m → m < n → a m ≠ k) →
      ∃ p, p.Prime ∧ p ∣ a (n - 1) ∧ (n = 2 ∨ ¬ p ∣ a (n - 2)) ∧ ¬ p ∣ k

theorem main : ∀ a : ℕ → ℕ, IsA280866 a → Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a280866
