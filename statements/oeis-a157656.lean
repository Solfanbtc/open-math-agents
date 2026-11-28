import Mathlib

/-!
# A157656: Maximal possible number of states in a minimal deterministic automaton, equivalent to an n-state nondeterministic automaton over 1-symbol alphabet.

Source: https://oeis.org/A157656 (OEIS Foundation, CC BY-SA 4.0; conjecture by Rustem
Aidagulov).
Credit: @Solfanbtc

Alternative definition (OEIS): consider a labyrinth of n rooms, one designated as the start room,
connected by one-way corridors. Let R(k) be the set of rooms that can be reached from the start
room after passing through exactly k corridors. a(n) is the largest possible size of the
(finite) set {R(0), R(1), R(2), ...}.

Conjecture (OEIS): a(n) = A059100(n-1) holds only for all n < 20 as well as n = 22 and n = 23
(A059100(m) = m^2 + 2).

Formalization notes.
* We use the entry's labyrinth definition: rooms are Fin n, corridors a relation
  E : Fin n → Fin n → Bool, R(0) = {s} and R(k+1) is the set of rooms reachable by one corridor
  from a room of R(k) (possibly empty). a(n) is the maximum over E and s of the number of
  distinct sets R(k), k ≥ 0 (at most 2^n, so the maximum exists); the offset is 1.
* "Holds only for n < 20 and n = 22, 23" together with the entry's "for small n,
  a(n) = A059100(n-1)" is the equivalence: for n ≥ 1, a(n) = (n-1)^2 + 2 iff n < 20, n = 22
  or n = 23.
* Python brute force over all labyrinths gives a(1..4) = 2, 3, 6, 11, the listed terms.
-/

namespace OMA.S_oeis_a157656

/-- R(k): the rooms reachable from s by exactly k corridors. -/
def reach {n : ℕ} (E : Fin n → Fin n → Bool) (s : Fin n) : ℕ → Finset (Fin n)
  | 0 => {s}
  | k + 1 => Finset.univ.filter fun j => ∃ i ∈ reach E s k, E i j = true

/-- A157656(n), n ≥ 1: the largest number of distinct R(k). -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {m | ∃ (E : Fin n → Fin n → Bool) (s : Fin n), (Set.range (reach E s)).ncard = m}

theorem main : ∀ n : ℕ, 1 ≤ n → (a n = (n - 1) ^ 2 + 2 ↔ n < 20 ∨ n = 22 ∨ n = 23) := by
  sorry

end OMA.S_oeis_a157656
