import Mathlib

/-!
# A131971: a(0) = a(1) = a(2) = 1; a(n) = (a(n-1) + a(n-2) + a(n-3)) mod n.

Source: https://oeis.org/A131971
Credit: @Solfanbtc

`a(0) = a(1) = a(2) = 1` and `a(n) = (a(n-1) + a(n-2) + a(n-3)) mod n` for `n ≥ 3`:
1, 1, 1, 0, 2, 3, 5, 3, 3, 2, 8, ...

Conjectures (OEIS %C): the three Klaus Brockhaus conjectures for A096535, carried over to this
tribonacci analog. All three are stated, joined by `∧`.
1. Every number appears infinitely often: for every `k ≥ 0` and every `N` there is `i > N` with
   `a(i) = k`. This is the same form as upstream `OeisA96535.conjecture` for the Fibonacci analog.
2. `a(j) = a(j-1) + a(j-2) + a(j-3)` and `a(j) = a(j-1) + a(j-2) + a(j-3) - j` occur approximately
   equally often: `x_n / y_n → 1`, where `x_n` and `y_n` count the `3 ≤ j ≤ n` of each kind.
3. There are runs of arbitrary length `k`: some `g` with `a(g+h) = a(g+h-1) + a(g+h-2) + a(g+h-3)`
   for `h = 1, ..., k`.

Warning, from a Python computation over `j < 2·10^6`: here a third case `a(j) = s - 2j` also occurs,
where `s = a(j-1) + a(j-2) + a(j-3)`. The counts are about 332747 (`s`), 1333242 (`s - j`) and
334008 (`s - 2j`), so `x_n / y_n ≈ 0.25`. This fits the heuristic that `s` behaves like a sum of
three uniform values in `[0, j)`, giving ratios `1/6 : 2/3 : 1/6`. Conjecture 2, carried over
verbatim, therefore appears to be false. It is stated as the source gives it; a disproof would be
a valid outcome. Every value `0..9` occurs at least 5 times, and runs of length 8 occur.
-/

namespace OMA.S_oeis_a131971

/-- A131971. -/
def a : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | n + 3 => (a (n + 2) + a (n + 1) + a n) % (n + 3)

/-- `a(j)` equals the plain tribonacci sum of the previous three terms. -/
def Plain (j : ℕ) : Prop := (a j : ℤ) = a (j - 1) + a (j - 2) + a (j - 3)

/-- `a(j)` equals that sum minus `j`. -/
def MinusJ (j : ℕ) : Prop := (a j : ℤ) = a (j - 1) + a (j - 2) + a (j - 3) - j

instance : DecidablePred Plain := fun j => by unfold Plain; infer_instance
instance : DecidablePred MinusJ := fun j => by unfold MinusJ; infer_instance

theorem main :
    (∀ k N : ℕ, ∃ i > N, a i = k) ∧
    Filter.Tendsto (fun n : ℕ => (((Finset.Icc 3 n).filter Plain).card : ℝ) /
      ((Finset.Icc 3 n).filter MinusJ).card) Filter.atTop (nhds 1) ∧
    (∀ k : ℕ, ∃ g : ℕ, 3 ≤ g + 1 ∧ ∀ h ∈ Finset.Icc 1 k, Plain (g + h)) := by
  sorry

end OMA.S_oeis_a131971
