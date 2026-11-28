import Mathlib

/-!
# A132947: Retrograde trajectory of 13 under map n -> A132948(n).

Source: https://oeis.org/A132947
Credit: @Solfanbtc

A132948 (offset 1): `b(n)` is the smallest `k` not occurring earlier such that `k ∣ prime(n) - 1`:
1, 2, 4, 3, 5, 6, 8, 9, 11, 7, ... It is a permutation of the positive integers (OEIS %C). A132947
(offset 0) is the retrograde trajectory of 13 under `b`: `x(0) = 13`, `x(i+1) = b⁻¹(x(i))`, the unique
`m ≥ 1` with `b(m) = x(i)`. E.g. `b(16) = 13`, so `x(1) = 16`. The data: 13, 16, 25, 26, 22, 19, ...
It is also the trajectory of 13 under the inverse permutation A132949.

Conjecture (K. Brockhaus, OEIS %C): the sequence is not periodic. Stated as: not eventually
periodic. For the injective map `b⁻¹` this is the same as 13 not lying on a cycle.

In Lean, `prime(n) = Nat.nth Nat.Prime (n - 1)`. The divisor search runs over
`List.range (prime(n))`, since a divisor `k ≥ 1` of `prime(n) - 1 ≥ 1` is at most `prime(n) - 1`.
If no unused divisor existed the value would be the junk 0, which cannot happen because A132948
is well defined. `b⁻¹(x) = sInf {m | 1 ≤ m ∧ b m = x}`. Recomputed in Python, the same rule reproduces A132948's
data and the first 31 terms of A132947.
-/

namespace OMA.S_oeis_a132947

/-- `terms n = [b(n), ..., b(1)]` for A132948, most recent first (`terms 0 = []`). -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let l := terms n
    let p := Nat.nth Nat.Prime n
    ((List.range p).find? (fun k => 0 < k ∧ k ∣ p - 1 ∧ k ∉ l)).getD 0 :: l

/-- A132948(n) for `n ≥ 1`. -/
noncomputable def b (n : ℕ) : ℕ := (terms n).headD 0

/-- The inverse permutation A132949. -/
noncomputable def bInv (x : ℕ) : ℕ := sInf {m : ℕ | 1 ≤ m ∧ b m = x}

/-- A132947(i): the retrograde trajectory of 13. -/
noncomputable def x (i : ℕ) : ℕ := bInv^[i] 13

theorem main : ¬ ∃ N T : ℕ, 0 < T ∧ ∀ i ≥ N, x (i + T) = x i := by
  sorry

end OMA.S_oeis_a132947
