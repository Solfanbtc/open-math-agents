import Mathlib

/-!
# A213537: Record first differences of base sequence A213536 (a cousin prime recurrence sequence).

Source: https://oeis.org/A213537
Credit: @Solfanbtc

A213536 (offset 1): `a(1) = 14` and for `n > 1`, `a(n) = a(n-1) + gcd(n+5, a(n-1))` if `n` is
even, `a(n) = a(n-1) + gcd(n+1, a(n-1))` if `n` is odd. A213537 lists the record values of the
first differences `d(n) = a(n) - a(n-1)`, `n ≥ 2` (a value `d(n)` is a record if it exceeds all
`d(k)`, `2 ≤ k < n`; the first difference `d(2) = 7` is the first record).
Data: 7, 13, 37, 79, 163, 499, 1279, ..., 1563967, 3128887.

Conjectures (J. Benstock, OEIS A213536, referred to by A213537):
1. the record differences form a strict subset of the lesser cousin primes A023200
   (primes `p` with `p + 4` prime);
2. the record differences form an infinite sequence.
A third comment in A213536 describes a "pattern" for other differences `d`, but as written its
recurrence (`a(n) = gcd(n+p-2, a(n-1))`, without the `a(n-1) +`) is garbled and imprecise, so it
is not stated here.

Checked with python3: the recurrence reproduces the listed terms of A213536 and all 18 listed
records (the next one is 6258649); every record up to `n < 8·10^6` is a lesser cousin prime.
-/

namespace OMA.S_oeis_a213537

/-- `b m = A213536(m + 1)`. -/
def b : ℕ → ℕ
  | 0 => 14
  | m + 1 => b m + Nat.gcd (if Even (m + 2) then m + 2 + 5 else m + 2 + 1) (b m)

/-- `d n = A213536(n) - A213536(n-1)` for `n ≥ 2`. -/
def d (n : ℕ) : ℕ := b (n - 1) - b (n - 2)

/-- The set of record values of the first differences (the terms of A213537). -/
def records : Set ℕ := {r | ∃ n, 2 ≤ n ∧ d n = r ∧ ∀ k, 2 ≤ k → k < n → d k < d n}

/-- The lesser members of cousin prime pairs (A023200). -/
def lesserCousin : Set ℕ := {p | p.Prime ∧ (p + 4).Prime}

/-- Benstock's conjectures: the records are a strict subset of the lesser cousin primes, and
there are infinitely many records. -/
theorem main : records ⊂ lesserCousin ∧ records.Infinite := by
  sorry

end OMA.S_oeis_a213537
