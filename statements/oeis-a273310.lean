import Mathlib

/-!
# A273310: Number of active (ON, black) cells at stage 2^n-1 of the two-dimensional cellular automaton defined by "Rule 641", based on the 5-

Source: https://oeis.org/A273310
Credit: @Solfanbtc

Model (as in the entry's program and in `statements/oeis-a273309.lean`): on the whole plane
`ℤ × ℤ`, starting from a single ON cell at the origin at stage 0, the next state of a cell is bit
`c + 2s` of the rule number, where `c` is its own state and `s` the number of ON cells among its
four orthogonal neighbours (the background evolves too). `count r t` is the number of ON cells of
stage `t` in the square `[-t, t]^2`, and A273310(n) = `count 641 (2^n - 1)`:
1, 4, 40, 216, 952, 3960, 16120, ...

Conjecture (L. Blomberg, Jul 17 2016, OEIS A273310): Rules 649, 897 and 905 also generate this
sequence, i.e. `count r (2^n - 1) = count 641 (2^n - 1)` for `r ∈ {649, 897, 905}` and all `n ≥ 0`.

Not restated here: the entry's other conjectures (`a(n) = 4·4^n - 4·2^n - 8` for `n > 1`,
Barker's recurrence and g.f.) are implied by `oeis-a273309` (on main), whose claim
`A273309(t) = 4t^2 + 4t - 8` for odd `t > 1` gives the closed form at `t = 2^n - 1`, the recurrence
and g.f. then following by algebra and the first terms.
Python3 (numpy) simulation: the four rules give the same values, equal to the listed terms, for
`n ≤ 10`.
-/

namespace OMA.S_oeis_a273310

/-- Synchronous evolution of the outer totalistic rule `r` on `ℤ × ℤ` from one ON cell. -/
def state (r : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | t + 1, x, y =>
    let s := state r t
    r.testBit ((s x y).toNat + 2 * ((s (x - 1) y).toNat + (s (x + 1) y).toNat +
      (s x (y - 1)).toNat + (s x (y + 1)).toNat))

/-- The number of ON cells of stage `t` in the square `[-t, t]^2`. -/
def count (r t : ℕ) : ℕ :=
  ∑ x ∈ Finset.range (2 * t + 1), ∑ y ∈ Finset.range (2 * t + 1),
    if state r t ((x : ℤ) - t) ((y : ℤ) - t) then 1 else 0

/-- Blomberg's conjecture: Rules 649, 897 and 905 generate the same sequence as Rule 641. -/
theorem main : ∀ r ∈ ({649, 897, 905} : Finset ℕ), ∀ n : ℕ,
    count r (2 ^ n - 1) = count 641 (2 ^ n - 1) := by
  sorry

end OMA.S_oeis_a273310
