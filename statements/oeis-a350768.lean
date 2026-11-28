import Mathlib

/-!
# A350768: a(1)=1. Thereafter, if a(n) is a term that has appeared exactly k times prior to and including itself then a(n+1) is the number of terms prior to and including a(n) which have appeared exactly k times.

Source: https://oeis.org/A350768
Credit: @Solfanbtc

Claim (entry comment): every positive integer appears finitely many times. Stated as: for every
v, only finitely many n have a(n) = v. (The comment's examples, 1 appearing three times, 2 eight
times, 3 seven times, are consistent with this; it does not explicitly claim that every integer
appears at least once, so that is not part of the statement.)

Definition. a(1) = 1; if a(n) has appeared exactly k times among a(1..n), then a(n+1) is the
number of terms among a(1..n) whose value has appeared exactly k times, i.e. k times the number
of distinct values seen exactly k times (entry comments, M. De Vlieger's formula and Mathematica
program). `vals n = [a(1), ..., a(n+1)]`. A python run reproduces the 34 listed terms and the
counts 3, 8, 7 for the values 1, 2, 3 (over 2·10^5 terms).
-/

namespace OMA.S_oeis_a350768

/-- The next term after the list `l` of terms so far (last term = current a(n)). -/
def next (l : List ℕ) : ℕ :=
  let k := l.count (l.getLastD 0)
  k * (l.dedup.filter fun v => l.count v = k).length

/-- `vals n = [a(1), ..., a(n+1)]`. -/
def vals : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => vals n ++ [next (vals n)]

/-- A350768(n) for n ≥ 1. -/
def a (n : ℕ) : ℕ := (vals (n - 1)).getD (n - 1) 0

theorem main : ∀ v : ℕ, 0 < v → {n : ℕ | 1 ≤ n ∧ a n = v}.Finite := by
  sorry

end OMA.S_oeis_a350768
