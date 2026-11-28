import Mathlib

/-!
# A252486: Smallest k such that n^6 = a_1^6+...+a_k^6 where all the a_i are positive integers less than n.

Source: https://oeis.org/A252486
Credit: @Solfanbtc

Claim (entry comment, M. F. Hasler): the sequence is bounded by its initial term, i.e.
a(n) ≤ a(2) = 64 for all n ≥ 2 (a(2) = 64 since 2^6 = 64·1^6 and 1 is the only positive integer
below 2). The further remark ("probably even a(3) = 36, a(5) = 29, a(6) = 22 and some more are
followed only by smaller terms") is hedged and not part of the statement.

Formalization. a(n) ≤ 64 means that n^6 is a sum of k ≤ 64 sixth powers of positive integers less
than n. This is stated directly as an existence claim, equivalent to the bound on the minimum since
some representation always exists (n^6 copies of 1^6). For context, the entry notes that a(n) ≤ 73
by Waring's g(6) = 73 and that a(n) ≤ 24 for all sufficiently large n.
-/

namespace OMA.S_oeis_a252486

theorem main : ∀ n : ℕ, 2 ≤ n →
    ∃ k ≤ 64, ∃ f : Fin k → ℕ, (∀ i, 0 < f i ∧ f i < n) ∧ ∑ i, f i ^ 6 = n ^ 6 := by
  sorry

end OMA.S_oeis_a252486
