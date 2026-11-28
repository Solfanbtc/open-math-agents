import Mathlib

/-!
# A307744: A fractal function, related to ruler functions and the Cantor set. a(1) = 0; for m >= 0, a(3m) = 1; for m >= 1, a(3m-1) = a(m-1) + sign(a(m-1)), a(3m+1) = a(m+1) + sign(a(m+1)).

Source: https://oeis.org/A307744
Credit: @Solfanbtc

Claims (entry formulas, both marked conjectured), stated together, where a is extended to negative
n by a(n) = a(-n) (entry comment) and A094373(0) = 1, A094373(j) = 2^(j-1) + 1 for j ≥ 1:
1. Σ_{n=-3^k..3^k-1} A094373(a(n)) = 3·4^k for all k ≥ 0;
2. Σ_{n=-3m..3m-1} A094373(a(n)) = 4·Σ_{n=-m..m-1} A094373(a(n)) for all m ≥ 0 (m = 0 is
   trivial; claim 1 follows from claim 2 by induction, both are stated as in the entry).

Definition (the name): a(1) = 0, a(3m) = 1, a(3m-1) = a(m-1) + sign(a(m-1)) for m ≥ 1, and
a(3m+1) = a(m+1) + sign(a(m+1)) for m ≥ 1. All values are ≥ 0, so sign(x) is [x > 0]. Each index
on the right is smaller than the left one, so values are computed in order of n. A python check
reproduces the 34 listed terms, claim 1 for k < 10, and claim 2 for m < 3000.
-/

namespace OMA.S_oeis_a307744

/-- The value at `n` from the list `l = [a(0), ..., a(n-1)]`. -/
def step (n : ℕ) (l : List ℕ) : ℕ :=
  let b := fun i => l.getD i 0
  let s := fun x : ℕ => x + if 0 < x then 1 else 0
  if n = 1 then 0
  else if n % 3 = 0 then 1
  else if n % 3 = 2 then s (b ((n + 1) / 3 - 1))
  else s (b ((n - 1) / 3 + 1))

/-- `vals n = [a(0), ..., a(n)]`. -/
def vals : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => vals n ++ [step (n + 1) (vals n)]

/-- A307744(n) for n ≥ 0. -/
def a (n : ℕ) : ℕ := (vals n).getD n 0

/-- a extended to ℤ by a(n) = a(-n). -/
def aZ (n : ℤ) : ℕ := a n.natAbs

/-- A094373. -/
def A094373 (j : ℕ) : ℕ := if j = 0 then 1 else 2 ^ (j - 1) + 1

/-- Σ_{n=lo..hi} A094373(a(n)). -/
def S (lo hi : ℤ) : ℕ := ∑ i ∈ Finset.range (hi - lo + 1).toNat, A094373 (aZ (lo + i))

theorem main :
    (∀ k : ℕ, S (-(3 ^ k : ℤ)) (3 ^ k - 1) = 3 * 4 ^ k) ∧
    (∀ m : ℕ, S (-(3 * m : ℤ)) (3 * m - 1) = 4 * S (-(m : ℤ)) (m - 1)) := by
  sorry

end OMA.S_oeis_a307744
