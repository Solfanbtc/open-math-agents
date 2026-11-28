import Mathlib

/-!
# A237593: Triangle read by rows in which row n lists the elements of the n-th row of A237591 followed by the same elements in reverse order.

Source: https://oeis.org/A237593
Credit: @Solfanbtc

Claims (entry comments, Omar E. Pol), stated together:
* Conjecture 1: the area under the n-th Dyck path equals A024916(n) = Σ_{m ≤ n} σ(m).
* Conjecture 2: two adjacent Dyck paths never cross, i.e. the region under the (n-1)-st path lies
  inside the region under the n-th path. (With Conjecture 1, the area between them is then
  σ(n), the "hence" clause of the comment.)
Checked by Michel Marcus (n ≤ 10000) and Hartmut F. W. Hoft (n ≤ 30000); no proof is cited.

Definitions.
* A235791(n,k): number of m ≤ n with a partition into exactly k consecutive parts
  (m = k·a + k(k-1)/2 with a ≥ 1), i.e. ⌊(n - k(k-1)/2)/k⌋ (0 when negative).
* A237591(n,k) = A235791(n,k) - A235791(n,k+1), for 1 ≤ k ≤ j(n) = ⌊(√(8n+1) - 1)/2⌋.
* Row n of A237593: the j(n) entries of row n of A237591, then the same entries reversed.
* The n-th Dyck path starts at (n, 0), its segments have the row's lengths, alternately
  vertical (up) and horizontal (left), starting vertically, and it ends at (0, n). The region
  under it is described by the height of each unit column [c, c+1], 0 ≤ c < n (height 0
  outside); its area is the sum of these heights. "Never cross" means column heights for n-1
  are at most those for n.
A python check: the rows reproduce all 90 listed terms, and both conjectures hold for n < 1500.
-/

namespace OMA.S_oeis_a237593

/-- A235791(n,k). -/
def A235791 (n k : ℕ) : ℕ := (n - k * (k - 1) / 2) / k

/-- Row n of A237593. -/
def row (n : ℕ) : List ℕ :=
  let j := (Nat.sqrt (8 * n + 1) - 1) / 2
  let l := (List.range j).map fun i => A235791 n (i + 1) - A235791 n (i + 2)
  l ++ l.reverse

/-- Column heights along a path: `vert` says whether the next segment is vertical, `y` is the
current height; horizontal segments of length t produce t columns (listed right to left). -/
def go : List ℕ → Bool → ℕ → List ℕ
  | [], _, _ => []
  | t :: r, true, y => go r false (y + t)
  | t :: r, false, y => List.replicate t y ++ go r true y

/-- Height of the n-th Dyck path over the unit column [c, c+1]. -/
def H (n c : ℕ) : ℕ := if c < n then (go (row n) true 0).getD (n - 1 - c) 0 else 0

/-- Area under the n-th Dyck path. -/
def area (n : ℕ) : ℕ := ∑ c ∈ Finset.range n, H n c

theorem main :
    (∀ n : ℕ, 1 ≤ n → area n = ∑ m ∈ Finset.Icc 1 n, ArithmeticFunction.sigma 1 m) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ c : ℕ, H (n - 1) c ≤ H n c) := by
  sorry

end OMA.S_oeis_a237593
