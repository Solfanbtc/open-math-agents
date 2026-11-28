import Mathlib

/-!
# A289827: a(n) = largest m <= n such that pi(m + n) = pi(m) + pi(n), where pi function is A000720 (with pi(0) = 0).

Source: https://oeis.org/A289827
Credit: @Solfanbtc

Claims (entry comments), stated together:
* First conjecture: for n > 1, a(n) ∈ {1, 2, 4, 10}.
* Third conjecture (T. Ordowski): π(x+y) < π(x) + π(y) for x, y ≥ 11.
The entry's second conjecture, the second Hardy–Littlewood conjecture π(x+y) ≤ π(x) + π(y) for
x, y ≥ 2, is already stated in this repository (statements/oeis-a000720.lean) and is not repeated.
Neither of the two claims here follows from it: the third is strict, and the first pins down the
values of a(n).

Conventions: π = `Nat.primeCounting` (π(0) = 0); a(n) is the largest m ∈ [0, n] with
π(m+n) = π(m) + π(n) (m = 0 always qualifies, so a(n) is defined). A python check reproduces the
listed terms 0, 2, 2, 4, 2, 2, 1, 1, 4, 10, ... (offset 1), the first claim for 2 ≤ n < 6000, and
the third claim for 11 ≤ x, y < 3000.
-/

namespace OMA.S_oeis_a289827

/-- A289827(n): largest m ≤ n with π(m + n) = π(m) + π(n). -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter fun m =>
    Nat.primeCounting (m + n) = Nat.primeCounting m + Nat.primeCounting n).max' ⟨0, by simp⟩

theorem main :
    (∀ n : ℕ, 1 < n → a n ∈ ({1, 2, 4, 10} : Finset ℕ)) ∧
    (∀ x y : ℕ, 11 ≤ x → 11 ≤ y →
      Nat.primeCounting (x + y) < Nat.primeCounting x + Nat.primeCounting y) := by
  sorry

end OMA.S_oeis_a289827
