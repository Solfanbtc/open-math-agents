import Mathlib

/-!
# A393131: a(n) = EulerPhi(2*n+1)/A329726(n); index of witnesses for Solovay-Strassen primality test of 2*n+1 as a subgroup of (Z/(2*n+1)Z)*.

Source: https://oeis.org/A393131
Credit: @Solfanbtc

Claim (entry comment): every even number occurs infinitely many times in the sequence. Stated for
every even m ≥ 2 (all terms are ≥ 1, so 0 never occurs and is not meant).

Definition (entry comment). For k = 2n + 1, a(n) is the index in (ℤ/kℤ)^* of the subgroup
{x ∈ (ℤ/kℤ)^* : x^n ≡ Jacobi(x, k) (mod k)} (the Euler–Jacobi liars, counted by A329726), i.e.
a(n) = φ(k) / #{such x}. The subgroup always contains 1, so the division is exact. A python check
reproduces the 31 listed terms; below n = 6000 the even values 2, 4, 6, 8, ... occur 2, 11, 14,
6, ... times.
-/

namespace OMA.S_oeis_a393131

/-- Number of x ∈ (ℤ/(2n+1)ℤ)^* with x^n = Jacobi(x, 2n+1) (A329726). -/
def liars (n : ℕ) : ℕ :=
  (Finset.univ.filter fun x : (ZMod (2 * n + 1))ˣ =>
    (x : ZMod (2 * n + 1)) ^ n = ((jacobiSym (x : ZMod (2 * n + 1)).val (2 * n + 1) : ℤ) :
      ZMod (2 * n + 1))).card

/-- A393131(n) = φ(2n+1) / A329726(n). -/
def a (n : ℕ) : ℕ := Nat.totient (2 * n + 1) / liars n

theorem main : ∀ m : ℕ, 0 < m → Even m → {n : ℕ | 1 ≤ n ∧ a n = m}.Infinite := by
  sorry

end OMA.S_oeis_a393131
