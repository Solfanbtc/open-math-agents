import Mathlib

/-!
# A160218: Index at which n-th prime occurs in A160256, or -1 if the prime never occurs.

Source: https://oeis.org/A160218 (OEIS Foundation, CC BY-SA 4.0). A160256: a(1) = 1, a(2) = 2;
for n ≥ 3, a(n) = the smallest positive integer not occurring earlier in the sequence such that
a(n)*a(n-1)/a(n-2) is an integer.
Credit: @Solfanbtc

Conjectures (OEIS, A160218):
1. Primes occur in A160256 in increasing order.
2. All primes occur in A160256.
3. Except for A160256(4) = 4, the least positive integer which does not occur in A160256 up to
   a given index is always a prime.
4. A160256(a(n)) is always the least positive integer which did not occur earlier in A160256.
All four are stated, as a conjunction.

Formalization notes.
* A160256 is given by its greedy specification (offset 1), which determines it uniquely (each
  term is a least element; a multiple of a(n-2) always qualifies, so terms exist).
* Conjecture 3: after the first n terms (n ≥ 1) the least positive integer not yet used is
  prime, except after the first 3 terms (1, 2, 3), when it is 4 = A160256(4).
* Conjecture 4: whenever A160256(m) is prime, it is the least positive integer not among
  A160256(1), ..., A160256(m-1) (A160218(n) is the index m of the n-th prime).
* Python: the rule reproduces the 25 listed terms of A160256; in its first 3000 terms the primes
  2, 3, 5, 7, 11, 13, 17 occur at indices 2, 3, 14, 20, 32, 301, 1065 (the data of A160218),
  each as the least missing number, and the only non-prime least missing number is 4, after
  index 3.
-/

namespace OMA.S_oeis_a160218

/-- The specification of A160256. -/
def IsA160256 (b : ℕ → ℕ) : Prop :=
  b 1 = 1 ∧ b 2 = 2 ∧ ∀ n, 3 ≤ n →
    0 < b n ∧ (∀ m, 1 ≤ m → m < n → b m ≠ b n) ∧ b (n - 2) ∣ b n * b (n - 1) ∧
    ∀ k, 0 < k → k < b n → (∀ m, 1 ≤ m → m < n → b m ≠ k) → ¬ b (n - 2) ∣ k * b (n - 1)

/-- The least positive integer not among b(1), ..., b(n). -/
noncomputable def leastMissing (b : ℕ → ℕ) (n : ℕ) : ℕ :=
  sInf {k | 0 < k ∧ ∀ m, 1 ≤ m → m ≤ n → b m ≠ k}

theorem main : ∀ b : ℕ → ℕ, IsA160256 b →
    (∀ m n, 1 ≤ m → 1 ≤ n → (b m).Prime → (b n).Prime → b m < b n → m < n) ∧
    (∀ p, p.Prime → ∃ n, 1 ≤ n ∧ b n = p) ∧
    (∀ n, 1 ≤ n → n ≠ 3 → (leastMissing b n).Prime) ∧
    (∀ m, 1 ≤ m → (b m).Prime → b m = leastMissing b (m - 1)) := by
  sorry

end OMA.S_oeis_a160218
