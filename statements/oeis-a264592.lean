import Mathlib

/-!
# A264592: Let G[1](q) denote the g.f. for A003114 and G[2](q) the g.f. for A003106 (the two Rogers-Ramanujan identities). For i>=3, let G[i](q) = (G[i-1](q)-G[i-2](q))/q^(i-2). Sequence gives coefficients of G[5](q).

Source: https://oeis.org/A264592
Credit: @Solfanbtc

Claim (entry comment): G[i](q) = 1 + O(q^i) for all i ≥ 1.
Status: this follows from the Andrews–Baxter formula G[i](q) = Σ_{m≥0} q^(m(m+i-1)) / ((1-q)⋯(1-q^m))
(G. E. Andrews and R. J. Baxter, eq. (5.1), quoted in the entry by Wolfdieter Lang, 2016), whose
m = 1 term is q^i/(1-q); it is stated here as the entry states it.

Sign of the recursion (minimal fix). Read literally, the name's recursion
G[i] = (G[i-1] - G[i-2])/q^(i-2) gives G[3] = -1 - q^3 - ⋯ and G[5] = -1 - 2q - ⋯, contradicting
both the claim and the entry's own data (a(0) = 1, a(1..4) = 0). The intended recursion, the
Andrews–Baxter identity G[i-2] - G[i-1] = q^(i-2)·G[i] (e.g. G[1] - G[2] = q·G[3] from the
q-series), is used: G[i] = (G[i-2] - G[i-1])/q^(i-2). A python check with it reproduces all 31
listed terms of G[5] and the claim for i < 15.

Encoding. G[1] and G[2] have coefficients A003114(n) (partitions of n into parts ≡ ±1 mod 5) and
A003106(n) (parts ≡ ±2 mod 5), the product sides of the Rogers–Ramanujan identities. Division by
q^(i-2) is encoded as a coefficient shift. The statement says that for every i ≥ 1 the
coefficients of q^0, ..., q^(i-1) of G[i] are 1, 0, ..., 0. That makes each G[i-2] - G[i-1]
divisible by q^(i-2), so the shift is the true quotient and the statement is the claim.
-/

namespace OMA.S_oeis_a264592

/-- Number of partitions of `n` with all parts in residue classes `r` modulo 5. -/
def partsMod5 (r : Finset ℕ) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Nat.Partition n => ∀ x ∈ p.parts, x % 5 ∈ r).card

/-- Coefficient of q^n in G[i] (G[0] is unused and set to 0). -/
def G : ℕ → ℕ → ℤ
  | 0, _ => 0
  | 1, n => partsMod5 {1, 4} n
  | 2, n => partsMod5 {2, 3} n
  | i + 3, n => G (i + 1) (n + (i + 1)) - G (i + 2) (n + (i + 1))

/-- A264592(n): coefficient of q^n in G[5]. -/
def a (n : ℕ) : ℤ := G 5 n

theorem main : ∀ i : ℕ, 1 ≤ i → G i 0 = 1 ∧ ∀ k : ℕ, 1 ≤ k → k < i → G i k = 0 := by
  sorry

end OMA.S_oeis_a264592
