import Mathlib

/-!
# A117150: Retrograde trajectory of 4 under map k -> A094077(k).

Source: https://oeis.org/A117150
Credit: @Solfanbtc

A094077: `b(1) = 1`; for `n > 1`, `b(n) = b(n-1) + n` if `n` is even, and otherwise `b(n)` is the
smallest positive integer not yet in the sequence. It is a permutation of the positive integers
(its bisections are the complementary Beatty sequences A001951 and A001952). Its inverse is
A115966. The retrograde trajectory of 4 is `x(0) = 4`, `x(i+1) = b⁻¹(x(i))`, i.e. the unique
`m ≥ 1` with `b(m) = x(i)`: 4, 5, 7, 9, 13, 8, 11, ... (offset 0). Equivalently, the trajectory
of 4 under A115966.

Conjecture (K. Brockhaus, OEIS %C): the sequence is not periodic. Stated as: it is not
eventually periodic. Since `b⁻¹` is injective, eventual periodicity is the same as pure
periodicity, i.e. returning to 4, so the two readings agree.

In Lean `b⁻¹(x)` is `sInf {m | 1 ≤ m ∧ b m = x}`, which is the inverse because `b` is a
permutation of the positive integers. The smallest missing positive integer among
`b(1..n-1)` is at most `n`, so `firstMissing` searches `List.range (l.length + 2)`. Checks: `b(1..26)` was verified in
Lean (`decide`) against A094077's data, and the trajectory computed in Python reproduces all
54 listed terms of A117150.
-/

namespace OMA.S_oeis_a117150

/-- The smallest positive integer not in `l`. -/
def firstMissing (l : List ℕ) : ℕ :=
  ((List.range (l.length + 2)).filter (fun v => 0 < v ∧ v ∉ l)).headD 0

/-- `terms k = [b(k+1), ..., b(1)]` for A094077, most recent first. -/
def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 =>
    let l := terms k
    (if (k + 2) % 2 = 0 then l.headD 0 + (k + 2) else firstMissing l) :: l

/-- A094077(n) for `n ≥ 1`. -/
def b (n : ℕ) : ℕ := (terms (n - 1)).headD 0

/-- The inverse permutation A115966. -/
noncomputable def bInv (x : ℕ) : ℕ := sInf {m : ℕ | 1 ≤ m ∧ b m = x}

/-- A117150(i): the retrograde trajectory of 4. -/
noncomputable def x (i : ℕ) : ℕ := bInv^[i] 4

theorem main : ¬ ∃ N T : ℕ, 0 < T ∧ ∀ i ≥ N, x (i + T) = x i := by
  sorry

end OMA.S_oeis_a117150
