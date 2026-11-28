import Mathlib

/-!
# A167161: The Catapult Sequence.

Source: https://oeis.org/A167161 (OEIS Foundation, CC BY-SA 4.0).
Credit: @Solfanbtc

Definition (OEIS): begin with the nonnegative integers in their normal positions. Starting with
n = 0, the number in position n, which will be our a(n), "catapults" the neighbor to its right
a(n) spaces further to the right. Increment n and repeat. (Example: step 2, a(2) = 3 catapults 2
a distance of 3: 0,1,3,2,4,5,... becomes 0,1,3,4,5,6,2,7,8.)

Conjecture (OEIS): this sequence is a permutation of the nonnegative integers.

Formalization notes.
* `arr n i` is the number in position i before step n (arr 0 = identity). Step n with
  x = arr n n removes the number at position n+1 and reinserts it at position n+1+x, shifting
  the numbers at positions n+2, ..., n+1+x one place to the left. Positions ≤ n never change
  afterwards, so a(n) = arr n n.
* Each arr n is a permutation of ℕ, so a is injective; as the entry explains, the conjecture
  says that no number is catapulted infinitely often, i.e. a is also surjective. We state that
  a : ℕ → ℕ is a bijection.
* Python: the process reproduces the 72 listed terms. Numerical evidence AGAINST the
  conjecture: after 60000 steps the number 29 has still not appeared (every other number below
  200 has), and its distance ahead of the current position grows (1592, 2678, 7640, 62409 after
  3000, 10000, 30000, 60000 steps). So a disproof (29 is catapulted infinitely often) looks
  plausible.
-/

namespace OMA.S_oeis_a167161

/-- `arr n i`: the number in position i before step n. -/
def arr : ℕ → ℕ → ℕ
  | 0, i => i
  | n + 1, i =>
    let x := arr n n
    if i ≤ n then arr n i
    else if i < n + 1 + x then arr n (i + 1)
    else if i = n + 1 + x then arr n (n + 1)
    else arr n i

/-- A167161(n). -/
def a (n : ℕ) : ℕ := arr n n

theorem main : Function.Bijective a := by
  sorry

end OMA.S_oeis_a167161
