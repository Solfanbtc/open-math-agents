import Mathlib

/-!
# A166040: Number of times Sum_{i=1..u} J(i,2n+1) obtains value zero when u ranges from 1 to (2n+1). Here J(i,k) is the Jacobi symbol.

Source: https://oeis.org/A166040
Credit: @Solfanbtc

Claims (entry comment, "four bold conjectures" by Antti Karttunen, 2009), stated together:
1. all odd natural numbers occur in the sequence;
2. each of them occurs infinitely many times;
3. all even natural numbers occur;
4. each even number > 0 occurs only finitely many times.
(The entry adds that the last "can be disputed", e.g. 6 occurs at n = 10, 28, 360, 215832; it is
stated as the source lists it.)

Minimal fix in the definition. Read literally with u = 1..2n+1, the last step adds
J(2n+1, 2n+1) = 0 and counts a final zero twice; the listed data (0, 1, 2, 1, 0, 3, 4, 1, 4, 5, 6,
1, 0, 17, 8, ...) is reproduced exactly by counting u = 1..2n. So a(n) = #{u ∈ [1, 2n] :
Σ_{i=1..u} J(i, 2n+1) = 0} (offset 0; a(0) = 0). A python check confirms this on all 31 listed
terms.
-/

namespace OMA.S_oeis_a166040

/-- A166040(n): zeros of the partial sums Σ_{i ≤ u} J(i, 2n+1), u = 1..2n. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (2 * n)).filter fun u : ℕ =>
    ∑ i ∈ Finset.Icc (1 : ℕ) u, jacobiSym (i : ℤ) (2 * n + 1) = 0).card

theorem main :
    (∀ m : ℕ, Odd m → {n : ℕ | a n = m}.Infinite) ∧
    (∀ m : ℕ, Even m → ∃ n, a n = m) ∧
    (∀ m : ℕ, Even m → 0 < m → {n : ℕ | a n = m}.Finite) := by
  sorry

end OMA.S_oeis_a166040
