import Mathlib

/-!
# A127208: Union of all n-step Lucas sequences, that is, all sequences s(1-n) = s(2-n) = ... = s(-1) = -1, s(0) = n and for k > 0, s(k) = s(k-1) + ... + s(k-n).

Source: https://oeis.org/A127208
Credit: @Solfanbtc

Indices are shifted by `n - 1` so that they start at `0`. The `n`-step Lucas sequence (`n ≥ 2`)
is `t n i` with `t n i = -1` for `i < n - 1`, `t n (n-1) = n` and
`t n i = t n (i-1) + … + t n (i-n)` for `i ≥ n`; its terms are `t n i` for `i ≥ n` (`s(k)`,
`k ≥ 1`; the programs do not list `s(0) = n`). They begin `1, 3, 7, …, 2^n - 1`. The `n`-step
Fibonacci sequence (A124168) is `f n i` with `f n i = 0` for `i < n - 1`, `f n (n-1) = 1` and the
same recurrence; its positive terms are `f n i` for `i ≥ n - 1`. These recurrences determine `t`
and `f`; `main` quantifies over all `t`, `f` satisfying them.
Checked with python: the union of the Lucas sequences gives every term of %S, %T, %U, and both
conjectures below hold for all values `≤ 2^60` and all `2 ≤ n < 64`.

Conjectures (in the entry):
1. (Noe and Post) the only positive terms common to two distinct `n`-step Lucas sequences are the
   Mersenne numbers that begin each sequence, and `7`, `11` (in the 2- and 3-step) and `5071`
   (in the 3- and 4-step). Read literally ("begin each" = begin both), this fails at once: `7`
   begins every `n`-step sequence with `n ≥ 3` and also lies in the 2-step (Lucas) sequence, so it
   is common to the 2- and 4-step ones. The minimal fix stated: for `2 ≤ m < n`, a common term is
   a Mersenne number `2^j - 1` with `j ≤ n` (one that begins the `n`-step sequence), or `7`, `11`
   for `(m, n) = (2, 3)`, or `5071` for `(m, n) = (3, 4)`.
2. The intersection of this sequence with the union of the `n`-step Fibonacci sequences consists
   of `4, 21, 29`, the Mersenne numbers `2^j - 1` (`j ≥ 1`) and the Eulerian numbers of A127232,
   `2^(k-1) - k` for `k = A001792(m) = (m+2) 2^(m-1)`, `m ≥ 1` (`1, 120, 524268, …`).
-/

namespace OMA.S_oeis_a127208

/-- The `n`-step Lucas recurrences (shifted indices). -/
def IsLucas (t : ℕ → ℕ → ℤ) : Prop :=
  ∀ n i : ℕ, 2 ≤ n →
    (i < n - 1 → t n i = -1) ∧ (i = n - 1 → t n i = n) ∧
      (n ≤ i → t n i = ∑ j ∈ Finset.Icc 1 n, t n (i - j))

/-- The `n`-step Fibonacci recurrences (shifted indices). -/
def IsFib (f : ℕ → ℕ → ℤ) : Prop :=
  ∀ n i : ℕ, 2 ≤ n →
    (i < n - 1 → f n i = 0) ∧ (i = n - 1 → f n i = 1) ∧
      (n ≤ i → f n i = ∑ j ∈ Finset.Icc 1 n, f n (i - j))

/-- The terms of the `n`-step Lucas sequence. -/
def lucasTerms (t : ℕ → ℕ → ℤ) (n : ℕ) : Set ℤ := {x | ∃ i, n ≤ i ∧ t n i = x}

/-- The positive terms of the `n`-step Fibonacci sequence. -/
def fibTerms (f : ℕ → ℕ → ℤ) (n : ℕ) : Set ℤ := {x | ∃ i, n - 1 ≤ i ∧ f n i = x}

/-- The conjectured intersection of the Lucas and Fibonacci unions. -/
def predicted : Set ℤ :=
  {4, 21, 29} ∪ {x | ∃ j : ℕ, 1 ≤ j ∧ x = 2 ^ j - 1} ∪
    {x | ∃ m : ℕ, 1 ≤ m ∧ x = 2 ^ ((m + 2) * 2 ^ (m - 1) - 1) - ((m + 2) * 2 ^ (m - 1) : ℕ)}

/-- The two conjectures of A127208. -/
theorem main : ∀ t f : ℕ → ℕ → ℤ, IsLucas t → IsFib f →
    (∀ m n : ℕ, 2 ≤ m → m < n → ∀ x ∈ lucasTerms t m ∩ lucasTerms t n, 0 < x →
      (∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ x = 2 ^ j - 1) ∨
        (m = 2 ∧ n = 3 ∧ (x = 7 ∨ x = 11)) ∨ (m = 3 ∧ n = 4 ∧ x = 5071)) ∧
    ((⋃ n ∈ {n : ℕ | 2 ≤ n}, lucasTerms t n) ∩ (⋃ n ∈ {n : ℕ | 2 ≤ n}, fibTerms f n) =
      predicted) := by
  sorry

end OMA.S_oeis_a127208
