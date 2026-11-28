import Mathlib

/-!
# A398720: Triangle read by rows: T(n,k) in which the n-th row lists the weight distribution of square Single Parity Check Product (SPCP) [(n+1)^2, n^2, 4] code, 0 <= k <= n*floor(n/2).

Source: https://oeis.org/A398720
Credit: @Solfanbtc

Claim (entry formula): T(n, n(n-1)/2) = n! for n odd. The entry records a proof (Andrew R.
Epstein, Oct 2026): the complement of such a matrix has n ones and odd row and column sums, so it
is a permutation matrix. It is stated as the entry states it.

Definition (entry comment): T(n, k) is the number of n × n matrices over {0, 1} with exactly 2k
ones such that every row and every column contains an even number of ones. This description
reproduces the data. A python enumeration gives the 24 listed terms (rows 0..5 from the example
triangle) and T(3, 3) = 6, T(5, 10) = 120. The name's code parameters appear shifted by one from
the data (row 3 has 2^4 = 2^((3-1)^2) words), so the matrix description is used.
-/

namespace OMA.S_oeis_a398720

/-- T(n, k): n × n 0/1 matrices with 2k ones and all row and column sums even. -/
def T (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun M : Fin n → Fin n → Bool =>
    (∑ i, ∑ j, (if M i j then 1 else 0)) = 2 * k ∧
      (∀ i, Even (∑ j, (if M i j then 1 else 0))) ∧
      (∀ j, Even (∑ i, (if M i j then 1 else 0)))).card

theorem main : ∀ n : ℕ, Odd n → T n (n * (n - 1) / 2) = n.factorial := by
  sorry

end OMA.S_oeis_a398720
