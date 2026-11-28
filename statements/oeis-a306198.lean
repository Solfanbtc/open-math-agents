import Mathlib

/-!
# A306198: Multiplicative with a(p^e) = p^(e-1)*(p^2 - p - 1).

Source: https://oeis.org/A306198
Credit: @Solfanbtc

Claim (entry comment; conjecture as simplified by Jianing Song, Sep 2026). For n ≥ 1 and m coprime
to n let R(n,m) = Π_{p | n} (p - [m ≡ 1 (mod p)]). Let k ≠ 1 be a squarefree integer, b a positive
integer such that k·b² ≠ -1 and k·b² is not a perfect power, and n a positive integer divisible by
k if k ≡ 1 (mod 4), and by 4k otherwise. For gcd(m, n) = 1 let
Q(N) = #{primes p ≤ N : p ≡ m (mod n), k·b² is a primitive root modulo p}. Then
Q(N)/(C·π(N)) → 2·R(n,m)/a(n) if the Kronecker symbol (k/m) = -1, and → 0 if (k/m) = +1,
where C = Π_p (1 - 1/(p(p-1))) is Artin's constant.

Conventions.
* "Perfect power": k·b² = c^h for some integer c and some h ≥ 2.
* Divisibility by k or 4k is divisibility of the integer n by the integer k (or 4k), sign
  irrelevant.
* (k/m) is the Kronecker symbol. Since k | n and gcd(m, n) = 1 it is ±1. It is computed as
  (k/2)^v·J(k, m'), where m = 2^v·m' with m' odd, J is Mathlib's Jacobi symbol, and
  (k/2) = 1 if k ≡ ±1 (mod 8), -1 if k ≡ ±3 (mod 8) (k is odd whenever m is even here).
* "k·b² is a primitive root modulo p": its image in ZMod p has multiplicative order p - 1 (this
  excludes p | k·b²).
* "~" with value 0 is read as convergence to 0, as for the other value.
Sanity checks against the classical Artin densities: k = 5, n = 5 gives total density
(10/19 + 10/19)·C = C·(1 + 1/19), and k = -3, n = 3, m = 2 gives 6C/5, both the known values.
-/

namespace OMA.S_oeis_a306198

/-- A306198(n), multiplicative with a(p^e) = p^(e-1)·(p² - p - 1). -/
def a (n : ℕ) : ℕ := n.factorization.prod fun p e => p ^ (e - 1) * (p ^ 2 - p - 1)

/-- R(n,m) = Π_{p | n} (p - [m ≡ 1 (mod p)]). -/
def R (n m : ℕ) : ℕ := ∏ p ∈ n.primeFactors, (p - if m % p = 1 then 1 else 0)

/-- The Kronecker symbol (k/2). -/
def kron2 (k : ℤ) : ℤ := if k % 8 = 1 ∨ k % 8 = 7 then 1 else if k % 2 = 0 then 0 else -1

/-- The Kronecker symbol (k/m) for m ≥ 1. -/
def kron (k : ℤ) (m : ℕ) : ℤ :=
  kron2 k ^ padicValNat 2 m * jacobiSym k (m / 2 ^ padicValNat 2 m)

/-- Artin's constant. -/
noncomputable def ArtinConstant : ℝ := ∏' p : Nat.Primes, (1 - 1 / (p * (p - 1)) : ℝ)

/-- Q(N) = #{primes p ≤ N : p ≡ m (mod n), g is a primitive root mod p}. -/
noncomputable def Q (g : ℤ) (n m N : ℕ) : ℕ :=
  {p : ℕ | p ≤ N ∧ p.Prime ∧ p % n = m % n ∧ orderOf ((g : ZMod p)) = p - 1}.ncard

theorem main :
    ∀ k : ℤ, Squarefree k → k ≠ 1 → ∀ b : ℕ, 0 < b → k * b ^ 2 ≠ -1 →
      (¬ ∃ c : ℤ, ∃ h : ℕ, 2 ≤ h ∧ k * b ^ 2 = c ^ h) →
      ∀ n : ℕ, 0 < n → (if k % 4 = 1 then k ∣ (n : ℤ) else 4 * k ∣ (n : ℤ)) →
      ∀ m : ℕ, Nat.Coprime m n →
        Filter.Tendsto
          (fun N : ℕ => (Q (k * b ^ 2) n m N : ℝ) / (ArtinConstant * Nat.primeCounting N))
          Filter.atTop
          (nhds (if kron k m = -1 then 2 * (R n m : ℝ) / a n else 0)) := by
  sorry

end OMA.S_oeis_a306198
