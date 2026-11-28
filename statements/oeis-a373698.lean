import Mathlib

/-!
# A373698: a(n) = n for n <= 3; for n > 3, a(n) is the smallest unused positive number that shares a factor with the largest odd divisor of a(n-1).

Source: https://oeis.org/A373698 (Scott R. Shannon; OEIS Foundation, CC BY-SA 4.0).
Credit: @Solfanbtc

Conjectures (OEIS comments):
* "The terms studied are all concentrated along lines of different gradient, the prime numbers,
  which appear in their natural order, forming the lowermost line. [...] It is conjectured the
  above behaviors are true for all n."
* "It appears that when a prime p > 3 is a term, it is immediately preceded by a term 3*p and
  followed by a term 2*p. This is true for at least the first 500000 terms."

Formalization notes.
* Stated: the two precise behaviors, as a conjunction: (1) the primes appear in their natural
  order (a prime that is a term occurs before every larger prime that is a term), and (2) every
  prime p > 3 that is a term is immediately preceded by 3p and followed by 2p.
* Not stated: the remaining parts of the first comment (terms concentrated along lines of
  different gradients, which lines contain odd terms, numbers of prime factors per line). They
  describe the shape of the graph and have no precise mathematical content in the entry.
* The sequence is given by its greedy specification `IsA373698` (offset 1), which determines it
  uniquely. It exists: a power of 2 other than 2 is never a term (it shares no factor with an
  odd number > 1), so for n ≥ 4 the largest odd divisor of a(n-1) exceeds 1 and has infinitely
  many unused multiples.
* Python: the rule reproduces the 25 listed terms, and in the first 10^5 terms the primes occur
  in increasing order and each prime p > 3 is preceded by 3p and followed by 2p.
-/

namespace OMA.S_oeis_a373698

/-- The largest odd divisor of m. -/
def oddPart (m : ℕ) : ℕ := m / 2 ^ m.factorization 2

/-- The specification of A373698. -/
def IsA373698 (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 3 ∧
  ∀ n, 4 ≤ n →
    0 < a n ∧ (∀ m, 1 ≤ m → m < n → a m ≠ a n) ∧ Nat.gcd (a n) (oddPart (a (n - 1))) ≠ 1 ∧
    ∀ k, 0 < k → k < a n → (∀ m, 1 ≤ m → m < n → a m ≠ k) →
      Nat.gcd k (oddPart (a (n - 1))) = 1

theorem main : ∀ a : ℕ → ℕ, IsA373698 a →
    (∀ m n, 1 ≤ m → 1 ≤ n → (a m).Prime → (a n).Prime → a m < a n → m < n) ∧
    (∀ n, 1 ≤ n → (a n).Prime → 3 < a n →
      2 ≤ n ∧ a (n - 1) = 3 * a n ∧ a (n + 1) = 2 * a n) := by
  sorry

end OMA.S_oeis_a373698
