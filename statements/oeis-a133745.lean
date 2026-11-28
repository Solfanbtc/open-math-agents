import Mathlib

/-!
# A133745: Numbers n such that A133744(n) = 0.

Source: https://oeis.org/A133745 (Klaus Brockhaus, 2007; OEIS Foundation, CC BY-SA 4.0).
Related: A133744(n) = A062295(n) - A133743(n), where
* A062295 is the B_2 sequence of squares: a(n) is the smallest square such that the pairwise
  sums of not necessarily distinct elements are all distinct;
* A133743: a(n) is the smallest positive square such that the pairwise sums of distinct
  elements are all distinct.
Credit: @Solfanbtc

Conjecture (OEIS): the sequence is infinite, i.e. A062295(n) = A133743(n) for infinitely many n.

Formalization notes.
* Both sequences are greedy and strictly increasing (offset 1): each term is the least square
  larger than the previous term that keeps the sum condition (for A133743 this must be read with
  "larger than the previous term", otherwise a(2) = 1 would be allowed; the data has a(2) = 4).
  A133743 starts with a positive square, and A062295 does too (its data starts with 1).
* `seqB2 strict n` lists the first n terms. In `extend`, the candidate square roots k run over
  r+1, ..., r+B with r the root of the last term and B = 2·(sum of the terms) + 3. The search
  always succeeds: k = B qualifies, since k^2 > 2·max makes every new sum larger than every old
  sum and the new sums pairwise distinct. So the fallback value 0 is never used.
* Python and Lean #eval reproduce the listed terms of A062295 and A133743, and python finds
  exactly the first 18 listed terms of A133745 among n ≤ 800.
-/

namespace OMA.S_oeis_a133745

/-- Pairwise sums of elements of `l` are distinct: for index pairs i ≤ j and k ≤ m (with
i < j and k < m when `strict`), equal sums force equal index pairs. -/
def SumsDistinct (strict : Bool) (l : List ℕ) : Prop :=
  ∀ i j k m : Fin l.length, i ≤ j → k ≤ m →
    (strict = true → i < j ∧ k < m) →
    l.get i + l.get j = l.get k + l.get m → i = k ∧ j = m

instance (strict : Bool) (l : List ℕ) : Decidable (SumsDistinct strict l) := by
  unfold SumsDistinct; infer_instance

/-- Append the least square larger than the last term that keeps the sums distinct. -/
def extend (strict : Bool) (l : List ℕ) : List ℕ :=
  let r := Nat.sqrt (l.getLastD 0)
  let B := 2 * l.sum + 3
  let k := ((List.range' (r + 1) B).find?
    (fun k => decide (SumsDistinct strict (l ++ [k ^ 2])))).getD 0
  l ++ [k ^ 2]

/-- The first `n` terms of the greedy sequence. -/
def seqB2 (strict : Bool) : ℕ → List ℕ
  | 0 => []
  | n + 1 => extend strict (seqB2 strict n)

/-- A062295(n) (n ≥ 1): sums of not necessarily distinct elements are distinct. -/
def a062295 (n : ℕ) : ℕ := (seqB2 false n).getLastD 0

/-- A133743(n) (n ≥ 1): sums of distinct elements are distinct. -/
def a133743 (n : ℕ) : ℕ := (seqB2 true n).getLastD 0

theorem main : {n : ℕ | 1 ≤ n ∧ a062295 n = a133743 n}.Infinite := by
  sorry

end OMA.S_oeis_a133745
