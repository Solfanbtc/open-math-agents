import Mathlib

/-!
# A258173: Sum over all Dyck paths of semilength n of products over all peaks p of y_p, where y_p is the y-coordinate of peak p.

Source: https://oeis.org/A258173
Credit: @Solfanbtc

Claim (entry formula, conjectured by Mikhail Kurkov, 2024; also stated in A371567):
a(n) = A371567(n-1, 0) for n > 0 (and a(0) = 1).

Definitions.
* A Dyck path of semilength n is a word of 2n steps U (`true`) and D (`false`) whose prefixes never
  go below height 0 and which ends at height 0. A peak is a lattice point between two consecutive
  steps UD; its y-coordinate is the height after the U step. a(n) is the sum over all Dyck paths of
  semilength n of the product of the peak heights (empty product 1, so a(0) = 1).
* A371567: A(0,k) = k + 1 and A(n,k) = A(n-1,k+1) + (k+1)·Σ_{j=0..k} A(n-1,j).
A python check: the peak-height definition gives all 15 listed terms 1, 1, 3, 12, 58, 321, ...,
46441475253, and the claim holds for 1 ≤ n < 60.
-/

namespace OMA.S_oeis_a258173

/-- Height after the first `i` steps (`true` = up). -/
def height (w : List Bool) (i : ℕ) : ℤ := ((w.take i).map fun s => if s then (1 : ℤ) else -1).sum

/-- `w` is a Dyck path. -/
def IsDyck (w : List Bool) : Prop :=
  (∀ i ∈ Finset.range (w.length + 1), 0 ≤ height w i) ∧ height w w.length = 0

instance : DecidablePred IsDyck := fun w => by unfold IsDyck; infer_instance

/-- Product of the peak heights: over positions i with steps i (U) and i+1 (D), the height
after step i. -/
def peakProd (w : List Bool) : ℕ :=
  ((List.range w.length).filter fun i => w.getD i false = true ∧ w.getD (i + 1) true = false).foldl
    (fun acc i => acc * (height w (i + 1)).toNat) 1

/-- A258173(n). -/
def a (n : ℕ) : ℕ :=
  ∑ f ∈ (Finset.univ : Finset (Fin (2 * n) → Bool)).filter (fun f => IsDyck (List.ofFn f)),
    peakProd (List.ofFn f)

/-- Row n of A371567 as a function of k. -/
def A371567 : ℕ → ℕ → ℕ
  | 0, k => k + 1
  | n + 1, k => A371567 n (k + 1) + (k + 1) * ∑ j ∈ Finset.range (k + 1), A371567 n j

theorem main : ∀ n : ℕ, 0 < n → a n = A371567 (n - 1) 0 := by
  sorry

end OMA.S_oeis_a258173
