import Mathlib

/-!
# A387054: Elements of A388654 that do not lie in A070003.

Source: https://oeis.org/A387054 (OEIS Foundation, CC BY-SA 4.0; second conjecture by Michael
De Vlieger, Sep 23 2025).
Credit: @Solfanbtc

Definitions (OEIS):
* A070003: numbers divisible by the square of their largest prime factor.
* A388654: elements of an interval of natural numbers whose product is divisible by the square
  of the largest prime factor (single-element intervals are permitted; Erdős and Graham call
  such intervals "bad").
* A120944: composite squarefree numbers. A332785: nonsquarefree numbers that are not squareful
  (squareful = powerful: every prime factor occurs at least squared).

Conjectures (OEIS):
1. "It is conjectured that this sequence is asymptotically sparser than A070003 (Erdős problem
   #380)."
2. (De Vlieger) "This sequence is a proper subset of the union of A120944 and A332785."
Both are stated, as a conjunction.

Formalization notes.
* Definitions as in the merged statement OMAStatements/S_oeis_a389100.lean: an interval is
  [a, b] = {a, ..., b} with 1 ≤ a ≤ b, and "divisible by the square of the largest prime factor"
  means that the largest prime q dividing the number satisfies q^2 ∣ it.
* "Asymptotically sparser": the number of terms ≤ x is o(number of terms of A070003 ≤ x), i.e.
  the ratio of the two counting functions tends to 0.
* "Proper subset": every term is in the union, and the union has an element that is not a term.
* Python (intervals [a, b] with b ≤ 2a, which by the entry's Bertrand argument are the only bad
  ones) reproduces the 15 listed terms, and all terms below 3000 lie in the union.
-/

namespace OMA.S_oeis_a387054

open Filter Topology

/-- `m` is divisible by the square of its largest prime factor. -/
def SqGpfDvd (m : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ (∀ p : ℕ, p.Prime → p ∣ m → p ≤ q) ∧ q ^ 2 ∣ m

/-- A bad interval [a, b]. -/
def BadInterval (a b : ℕ) : Prop := 1 ≤ a ∧ a ≤ b ∧ SqGpfDvd (∏ i ∈ Finset.Icc a b, i)

/-- A070003. -/
def InA070003 (k : ℕ) : Prop := SqGpfDvd k

/-- A388654. -/
def InA388654 (k : ℕ) : Prop := ∃ a b : ℕ, BadInterval a b ∧ a ≤ k ∧ k ≤ b

/-- A387054. -/
def InA387054 (k : ℕ) : Prop := InA388654 k ∧ ¬ InA070003 k

/-- Powerful (squareful): every prime factor occurs at least squared. -/
def Powerful (k : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ k → p ^ 2 ∣ k

/-- A120944 ∪ A332785: composite squarefree, or nonsquarefree and not powerful. -/
def InUnion (k : ℕ) : Prop :=
  (1 < k ∧ ¬ k.Prime ∧ Squarefree k) ∨ (¬ Squarefree k ∧ ¬ Powerful k)

theorem main :
    Tendsto (fun x : ℕ => ({k | k ≤ x ∧ InA387054 k}.ncard : ℝ) /
      ({k | k ≤ x ∧ InA070003 k}.ncard : ℝ)) atTop (𝓝 0) ∧
    ({k | InA387054 k} ⊆ {k | InUnion k} ∧ {k | InA387054 k} ≠ {k | InUnion k}) := by
  sorry

end OMA.S_oeis_a387054
