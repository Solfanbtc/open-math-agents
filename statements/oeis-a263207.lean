import Mathlib

/-!
# A263207: Number of integer solutions for Product{k=1..n}(c(k) + 1) = 2 * Product{k=1..n}(c(k) - 1) with 1 < c(k) <= c(k+1).

Source: https://oeis.org/A263207 (conjecture by Martin Janecke, Dec 01 2015; OEIS Foundation,
CC BY-SA 4.0). Related: A204321 (start with 4; square the previous term and subtract it:
4, 12, 132, 17292, ...).
Credit: @Solfanbtc

Comment (OEIS): for any n >= 1 the solution given by c(k) = A204321(k) for k = 1..n-1 and
c(n) = A204321(n) - 1 always exists.

Conjecture (OEIS): there is no solution with a greater c(n). That is, every integer solution
c(1) ≤ ... ≤ c(n), all c(k) > 1, of Π (c(k) + 1) = 2 Π (c(k) - 1) has c(n) ≤ A204321(n) - 1.

Formalization notes.
* Solutions are indexed by k = 1..n (values at other indices are irrelevant). Since every
  c(k) ≥ 2, the natural-number subtraction c(k) - 1 is exact.
* The range is n ≥ 1, as in the comment (for n = 0 there are no solutions).
* A python search (exact rational arithmetic) finds 1, 2, 20, 374 solutions for n = 1..4, as
  in the data, with largest c(n) equal to 3, 11, 131, 17291 = A204321(n) - 1.
-/

namespace OMA.S_oeis_a263207

/-- A204321(k) for k ≥ 1: 4, 12, 132, ...; s(k+1) = s(k) (s(k) - 1). -/
def s : ℕ → ℕ
  | 0 => 4
  | 1 => 4
  | k + 2 => s (k + 1) * (s (k + 1) - 1)

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ c : ℕ → ℕ,
    (∀ k ∈ Finset.Icc 1 n, 1 < c k) →
    (∀ k, 1 ≤ k → k < n → c k ≤ c (k + 1)) →
    ∏ k ∈ Finset.Icc 1 n, (c k + 1) = 2 * ∏ k ∈ Finset.Icc 1 n, (c k - 1) →
    c n ≤ s n - 1 := by
  sorry

end OMA.S_oeis_a263207
