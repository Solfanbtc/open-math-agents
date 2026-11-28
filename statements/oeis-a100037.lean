import Mathlib

/-!
# A100037: Positions of occurrences of the natural numbers as a second subsequence in A100035.

Source: https://oeis.org/A100037
Credit: @Solfanbtc

A100035 (offset 1): `s(1) = 1`, and `s(k+1)` is a number that has not yet occurred as a neighbor
of the value `s(k)` (two values are neighbors when they occur at consecutive positions). It is
the greatest such number `< s(k)`, or, if there is none, the smallest such number `> s(k)`.
A100037 records the positions of the second disjoint copy of the natural numbers in A100035.
`a(1) = 4` is the position of the second occurrence of 1, and for `n > 1` (entry comment)
`s(a(n)) = n` and `s(m) ≠ n` for `a(n-1) ≤ m < a(n)`, i.e. `a(n)` is the first position
`≥ a(n-1)` holding the value `n`.

Conjecture (Ralf Stephan, May 15 2007): `a(n) = 2n^2 - n + 3`.

With `f(n) = 2n^2 - n + 3`, the conjecture is equivalent (by induction on `n`) to:
`f(1) = 4` is the second occurrence of 1, and for every `n ≥ 2`, `s(f(n)) = n` and `s(m) ≠ n`
for `f(n-1) ≤ m < f(n)`. This is the form stated. The Lean definition of `s` reproduces %S,
%T, %U of A100035, and a python check confirms the conjecture for `n < 300`.
-/

namespace OMA.S_oeis_a100037

/-- Whether `x` has already occurred next to the value `c` in the list `l` of earlier terms. -/
def adj (l : List ℕ) (c x : ℕ) : Bool :=
  (l.zip l.tail).any fun pq => (pq.1 == x && pq.2 == c) || (pq.1 == c && pq.2 == x)

/-- The next term of A100035 after the terms `l` (newest first). The value `c = l.head` has at
most `l.length` neighbors, so a free value `> c` occurs among the next `l.length + 1` numbers. -/
def next (l : List ℕ) : ℕ :=
  let c := l.headD 0
  match ((List.range c).reverse).find? (fun x => 0 < x && !adj l c x) with
  | some x => x
  | none => (((List.range (l.length + 2)).map fun i => c + 1 + i).find? fun x => !adj l c x).getD 0

/-- `terms k = [s(k+1), ..., s(1)]`. -/
def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- `s m` is A100035(m) (offset 1). -/
def s (m : ℕ) : ℕ := (terms (m - 1)).headD 0

/-- Stephan's formula `f(n) = 2n^2 - n + 3`. -/
def f (n : ℕ) : ℕ := 2 * n ^ 2 - n + 3

/-- Conjecture: `a(n) = 2n^2 - n + 3` for all `n ≥ 1`. -/
theorem main :
    (s (f 1) = 1 ∧ ∀ m : ℕ, 1 < m → m < f 1 → s m ≠ 1) ∧
    ∀ n : ℕ, 2 ≤ n → s (f n) = n ∧ ∀ m : ℕ, f (n - 1) ≤ m → m < f n → s m ≠ n := by
  sorry

end OMA.S_oeis_a100037
