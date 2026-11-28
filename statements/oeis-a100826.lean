import Mathlib

/-!
# A100826: a(1) = 1; a(n+1) = gcd(n,a(n))-th smallest positive integer not already in the sequence.

Source: https://oeis.org/A100826
Credit: @Solfanbtc

`a(1) = 1`, and `a(n+1)` is the `g`-th smallest positive integer not among `a(1), ..., a(n)`,
where `g = gcd(n, a(n))`. Then `a` is injective by construction.

Conjecture (entry comment): A100826 is probably a permutation of the positive integers. Since
`a` is injective, this means that every positive integer occurs, which is what is stated.

F. T. Adams-Watters adds that this holds iff `gcd(n, a(n)) = 1` infinitely often. He calls the
density of such `n` being `6/π^2` a natural conjecture (612 of the first 1000 `n`). That
density claim is not stated here: it is only offered as consistent with the data, and a python
check gives a proportion of `0.683` for `n < 2 * 10^5`, which does not support it. The
definition below reproduces %S, %T, %U.
-/

namespace OMA.S_oeis_a100826

/-- The `g`-th (1-based) smallest positive integer not in `l`. The numbers `1..max l + g`
contain at least `g` such integers, so the search range suffices. -/
def kthMissing (l : List ℕ) (g : ℕ) : ℕ :=
  (((List.range (l.foldr max 0 + g + 1)).filter fun x => 0 < x ∧ x ∉ l)[g - 1]?).getD 0

/-- `terms n = [a(n), ..., a(1)]` for `n ≥ 1`. -/
def terms : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | (n + 2) =>
    let l := terms (n + 1)
    kthMissing l (Nat.gcd (n + 1) (l.headD 0)) :: l

/-- `a n` is A100826(n) (offset 1). -/
def a (n : ℕ) : ℕ := (terms n).headD 0

/-- Conjecture: A100826 is a permutation of the positive integers (every positive integer
occurs). -/
theorem main : ∀ m : ℕ, 0 < m → ∃ n : ℕ, 0 < n ∧ a n = m := by
  sorry

end OMA.S_oeis_a100826
