import Mathlib

/-!
# A164934: Number of different ways to select 3 disjoint subsets from {1..n} with equal element sum.

Source: https://oeis.org/A164934
Credit: @Solfanbtc

Claim (entry formula, conjectured by Vaclav Kotesovec, 2014): a(n) ~ 4^n / (π·√3·n³).

Definition. a(n) counts the unordered selections {A, B, C} of three pairwise disjoint nonempty
subsets of {1, ..., n} with equal element sums (the entry's examples: a(5) = 1 from {1,4}, {2,3},
{5}; nonempty is forced since otherwise all sums would be 0). Such A, B, C are automatically
distinct, so a(n) is the number of ordered triples divided by 3! = 6. An ordered triple is encoded
as an assignment of each element of {1..n} to A, B, C or none (`Fin 4`). A python check with
this definition reproduces the listed terms for n ≤ 10.
-/

namespace OMA.S_oeis_a164934

/-- Number of ordered triples: assignments g : {1..n} → {A, B, C, none} with all three classes
nonempty and of equal sum. -/
def ordered (n : ℕ) : ℕ :=
  (Finset.univ.filter fun g : Fin n → Fin 4 =>
    (∀ c : Fin 3, ∃ i, g i = c.castSucc) ∧
    (∀ c d : Fin 3, ∑ i, (if g i = c.castSucc then i.val + 1 else 0) =
      ∑ i, (if g i = d.castSucc then i.val + 1 else 0))).card

/-- A164934(n). -/
def a (n : ℕ) : ℕ := ordered n / 6

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n => 4 ^ n / (Real.pi * Real.sqrt 3 * (n : ℝ) ^ 3)) := by
  sorry

end OMA.S_oeis_a164934
