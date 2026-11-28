import Mathlib

/-!
# A124758: Product of the parts of the compositions in standard order.

Source: https://oeis.org/A124758
Credit: @Solfanbtc

The `k`-th composition in standard order (A066099) is obtained from the set of positions
(1-indexed) of the 1's in the reversed binary expansion of `k`: prepend 0, take first
differences, and reverse (G. Wiseman, OEIS %C). E.g. `k = 11` gives `(2, 1, 1)`. `a(k)` (offset 0)
is the product of its parts, with `a(0) = 1` for the empty composition.

Conjectures (M. Kurkov, Jul 11 2021, OEIS %F), all stated, joined by `∧`. Here
`v(n) = A007814(n)` is the 2-adic valuation, `A001511(n) = v(n) + 1`, `A001519(n+1) = F(2n+1)`
(Fibonacci), and `A011782(n) = 1, 1, 2, 4, 8, ...`.
1. `a(2n+1) = a(n)` for `n ≥ 0`.
2. For `n > 0`, `a(2n) = (1 + 1/A001511(n)) a(n)`. Cleared of denominators:
   `(v(n)+1) a(2n) = (v(n)+2) a(n)`.
3. For `n > 0`, `a(2n) = 2a(n) + a(n - 2^v(n)) - a(2n - 2^v(n))`, in `ℤ`.
4. `a(4n+2) = 2a(n)` and `a(4n) = 2a(2n) - a(n)`, stated as derived consequences of 2.
   The first is stated for `n ≥ 0`. The second is stated for `n > 0`, the range of 2 it is
   derived from (it also holds at `n = 0`).
5. `Σ_{k=0}^{2^n - 1} a(k) = A001519(n+1)` for `n ≥ 0`.
6. `a((4^n - 1)/3) = A011782(n)` for `n ≥ 0`.
7. `a(2^m (2^n - 1)) = m + 1` for `n > 0`, `m ≥ 0`.
All were checked in Python (1–4 for `n < 2^14`, 5 for `n < 15`, 6 for `n < 8`, 7 for
`n, m < 7`), and the definition reproduces the data, including `a(146) = 18`. The Lean definition was checked by `decide`: `a(0..19)`, `stc 11 = [2, 1, 1]`
and `a 146 = 18`.
-/

namespace OMA.S_oeis_a124758

/-- The `k`-th composition in standard order (A066099). -/
def stc (k : ℕ) : List ℕ :=
  let bits := Nat.digits 2 k
  let pos := ((List.range bits.length).filter (fun i => bits.getD i 0 = 1)).map (· + 1)
  (List.zipWith (fun x y => x - y) pos (0 :: pos)).reverse

/-- A124758(k): the product of the parts of the `k`-th composition. -/
def a (k : ℕ) : ℕ := (stc k).prod

/-- `A011782(n)`: `1` for `n = 0`, `2^(n-1)` for `n ≥ 1`. -/
def A011782 (n : ℕ) : ℕ := if n = 0 then 1 else 2 ^ (n - 1)

theorem main :
    (∀ n : ℕ, a (2 * n + 1) = a n) ∧
    (∀ n : ℕ, 0 < n →
      (padicValNat 2 n + 1) * a (2 * n) = (padicValNat 2 n + 2) * a n) ∧
    (∀ n : ℕ, 0 < n →
      (a (2 * n) : ℤ) = 2 * a n + a (n - 2 ^ padicValNat 2 n) - a (2 * n - 2 ^ padicValNat 2 n)) ∧
    (∀ n : ℕ, a (4 * n + 2) = 2 * a n) ∧
    (∀ n : ℕ, 0 < n → (a (4 * n) : ℤ) = 2 * a (2 * n) - a n) ∧
    (∀ n : ℕ, ∑ k ∈ Finset.range (2 ^ n), a k = Nat.fib (2 * n + 1)) ∧
    (∀ n : ℕ, a ((4 ^ n - 1) / 3) = A011782 n) ∧
    (∀ n m : ℕ, 0 < n → a (2 ^ m * (2 ^ n - 1)) = m + 1) := by
  sorry

end OMA.S_oeis_a124758
