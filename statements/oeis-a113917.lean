import Mathlib

/-!
# A113917: Maximal element of Image^inf({ 2 }) under repeated base-n zero-split squaring.

Source: https://oeis.org/A113917
Credit: @Solfanbtc

For a base `b ≥ 2`, `f_b(x)` is the set of numbers obtained by writing `x^2` in base `b` and
splitting it at its zero digits, keeping the nonempty blocks. E.g. `f_10(29648) = {4, 39, 879}`,
since `29648^2 = 879003904`. Starting from `{2}`, repeatedly add `f_b` of every element:
`Image_b(S) = S ∪ ⋃_{x ∈ S} f_b(x)`. `Image_b^∞({2})` is the union of all iterates, and
`a(b) = max Image_b^∞({2})` (offset 2).

Conjecture (H. van der Sanden, OEIS %C): `a(n)` is finite for all `n`, i.e. for every base
`n ≥ 2` the set `Image_n^∞({2})` is finite (a set of naturals has a maximum iff it is finite and
nonempty). Recomputed in Python: bases 2, 3, 4, 5, 6, 8 give the listed values
2, 1849, 2, 266423227914725931, 3100840870711697060720215047, 4.

Lean encoding: `Nat.digits` lists digits least significant first. Splitting that list at its
zeros gives the same blocks, each in least-significant-first order, which `Nat.ofDigits`
reads back correctly. Checked in Lean (`decide`): `zeroSplit 10 29648 = {4, 39, 879}` and
`iter 8 3 = {2, 4}`.
-/

namespace OMA.S_oeis_a113917

/-- `f_b(x)`: the numbers left after splitting `x^2` (base `b`) at its zero digits. -/
def zeroSplit (b x : ℕ) : Finset ℕ :=
  (((Nat.digits b (x ^ 2)).splitOn 0).filter (fun l => l ≠ [])).map (Nat.ofDigits b) |>.toFinset

/-- The `k`-th iterate `Image_b^k({2})`. -/
def iter (b : ℕ) : ℕ → Finset ℕ
  | 0 => {2}
  | k + 1 => iter b k ∪ (iter b k).biUnion (zeroSplit b)

/-- `Image_b^∞({2})`. -/
def closure (b : ℕ) : Set ℕ := {y | ∃ k, y ∈ iter b k}

theorem main : ∀ n : ℕ, 2 ≤ n → (closure n).Finite := by
  sorry

end OMA.S_oeis_a113917
