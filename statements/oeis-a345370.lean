import Mathlib

/-!
# A345370: a(n) is the number of distinct numbers of diagonal transversals that a diagonal Latin square of order n can have.

Source: https://oeis.org/A345370 (conjecture by Natalia Makarova, Oct 26 2021; OEIS
Foundation, CC BY-SA 4.0). Related: A287647 (minimum number of diagonal transversals in a
diagonal Latin square of order n), A287648 (maximum number).
Credit: @Solfanbtc

Definitions (A287647, A287648, comments by Eduard I. Vatutin): a diagonal Latin square is a Latin
square in which both the main diagonal and the main antidiagonal contain each element. A
diagonal transversal is a transversal that includes exactly one element from the main diagonal
and exactly one from the antidiagonal (for odd orders these can coincide at the center).

Conjecture (OEIS): a(12) = A287648(12) - A287647(12) + 1, i.e. every number between the minimum
and the maximum number of diagonal transversals of a diagonal Latin square of order 12 occurs.

Formalization notes.
* A Latin square of order n is `L : Fin n → Fin n → Fin n` whose rows and columns are
  bijective. A transversal is given by a permutation σ (cells (i, σ i)) such that
  i ↦ L i (σ i) is injective. A cell (i, j) is on the main diagonal iff j = i and on the
  antidiagonal iff i + j = n - 1.
* `counts n` is the set of numbers of diagonal transversals of diagonal Latin squares of order
  n. Then a(n) is its cardinality, A287648(n) its supremum and A287647(n) its infimum (it is a
  finite nonempty set for n = 12, as diagonal Latin squares of order 12 exist). The statement is
  the equation for n = 12 as written in the source, in ℤ.
* A python brute force of these definitions gives counts 1 = {1}, counts 4 = {4} and
  counts 5 = {1, 5}, matching a(1), a(4), a(5) and A287647, A287648 at n = 1, 4, 5.
-/

namespace OMA.S_oeis_a345370

/-- `L` is a diagonal Latin square of order n. -/
def IsDiagonalLatin {n : ℕ} (L : Fin n → Fin n → Fin n) : Prop :=
  (∀ i, Function.Bijective (L i)) ∧ (∀ j, Function.Bijective (fun i => L i j)) ∧
  Function.Bijective (fun i => L i i) ∧
  Function.Bijective (fun i : Fin n => L i (Fin.rev i))

/-- σ is a diagonal transversal of `L`: a transversal with exactly one cell on the main
diagonal and exactly one cell on the antidiagonal. -/
def IsDiagonalTransversal {n : ℕ} (L : Fin n → Fin n → Fin n) (σ : Equiv.Perm (Fin n)) : Prop :=
  Function.Injective (fun i => L i (σ i)) ∧
  (Finset.univ.filter (fun i => σ i = i)).card = 1 ∧
  (Finset.univ.filter (fun i => σ i = Fin.rev i)).card = 1

instance {n : ℕ} (L : Fin n → Fin n → Fin n) (σ : Equiv.Perm (Fin n)) :
    Decidable (IsDiagonalTransversal L σ) := by
  unfold IsDiagonalTransversal; infer_instance

/-- Number of diagonal transversals of `L`. -/
def numDiagTransversals {n : ℕ} (L : Fin n → Fin n → Fin n) : ℕ :=
  (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => IsDiagonalTransversal L σ)).card

/-- The set of numbers of diagonal transversals of diagonal Latin squares of order n. -/
def counts (n : ℕ) : Set ℕ :=
  {t | ∃ L : Fin n → Fin n → Fin n, IsDiagonalLatin L ∧ numDiagTransversals L = t}

theorem main :
    ((counts 12).ncard : ℤ) = ((sSup (counts 12) : ℕ) : ℤ) - ((sInf (counts 12) : ℕ) : ℤ) + 1 := by
  sorry

end OMA.S_oeis_a345370
