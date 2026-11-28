import Mathlib

/-!
# A109852: a(1)=1; a(2) = 2; for n >= 1 and 1 <= k < 2^n, a(2^n+k) is the least multiple of a(2^n-k) not included earlier and a(2^n) is the least number not included earlier.

Source: https://oeis.org/A109852
Credit: @Solfanbtc

`a(1) = 1`, `a(2) = 2`; for `n ≥ 1`, `a(2^n)` is the least positive integer not among the earlier
terms, and for `1 ≤ k < 2^n`, `a(2^n + k)` is the least multiple of `a(2^n - k)` not among the
earlier terms. Data: 1, 2, 3, 4, 6, 8, 5, 7, 10, 16, ... (`#eval` of the definition below
reproduces the first 70 terms).

Conjectures (in the entry):
1. `a(2^n)` is prime for every `n ∉ {0, 2}`;
2. (B. McEachen, 2014) for `n > 2`, every odd prime `> 4` is encountered in order at
   `a(2^n - 1), a(2^n)`: `a(7), a(8), a(15), a(16), a(31), a(32), ... = 5, 7, 11, 13, 17, 19, ...`,
   i.e. `a(2^n - 1) = prime(2n - 3)` and `a(2^n) = prime(2n - 2)` for `n ≥ 3` (with
   `prime(1) = 2`; below `prime(m) = Nat.nth Nat.Prime (m - 1)`).

python3 (terms up to `2^20`): both hold for `n ≤ 20`.
-/

namespace OMA.S_oeis_a109852

/-- The term following the list `l = [a(1), ..., a(m)]` (`m ≥ 2`), i.e. `a(m + 1)`. -/
def nextTerm (l : List ℕ) : ℕ :=
  let N := l.length + 1
  let e := Nat.log 2 N
  let k := N - 2 ^ e
  if k = 0 then
    ((List.range (l.length + 2)).filter (fun x => 0 < x && !l.contains x)).headD 0
  else
    let t := l.getD (2 ^ e - k - 1) 0
    ((List.range (l.length + 2)).map (fun j => (j + 1) * t)).filter (fun x => !l.contains x)
      |>.headD 0

/-- `init m = [a(1), ..., a(m + 2)]`. -/
def init : ℕ → List ℕ
  | 0 => [1, 2]
  | m + 1 => let l := init m; l ++ [nextTerm l]

/-- A109852(n), `n ≥ 1`. -/
def a (n : ℕ) : ℕ := (init n).getD (n - 1) 0

theorem main :
    (∀ n : ℕ, n ≠ 0 → n ≠ 2 → (a (2 ^ n)).Prime) ∧
    (∀ n : ℕ, 3 ≤ n →
      a (2 ^ n - 1) = Nat.nth Nat.Prime (2 * n - 4) ∧ a (2 ^ n) = Nat.nth Nat.Prime (2 * n - 3)) := by
  sorry

end OMA.S_oeis_a109852
