import Mathlib

/-!
# A172236: Array A(n,k) = n*A(n,k-1) + A(n,k-2) read by upward antidiagonals, starting A(n,0) = 0, A(n,1) = 1.

Source: https://oeis.org/A172236 (comments by Jianing Song, Jul 14 2018, corrected Jul 06 2019;
OEIS Foundation, CC BY-SA 4.0).
Credit: @Solfanbtc

Definitions (OEIS): E(n,m) is the smallest l such that m divides A(n,l); pi(n,m) is the Pisano
period of A(n,k) modulo m; z(n,m) = pi(n,m)/E(n,m) is the number of zeros in a period of
A(n,k) modulo m.

Conjectures (OEIS, table in the comments): among all odd primes p not dividing n^2 + 4 with
Legendre symbol ((n^2+4)/p) = 1, the proportions of z(n,p) = 1, 2, 4 are
* 1/6, 2/3, 1/6 (all "conjectured") for p ≡ 1 (mod 8);
* 1/2, 0, 1/2 (the 1/2's "conjectured") for p ≡ 5 (mod 8).

Formalization notes.
* Rows n ≥ 1 (the array of A073133 with the column A(n,0) added). E and the Pisano period are
  taken over positive l (l = 0 trivially works): E(n,m) = least l > 0 with m ∣ A(n,l), and
  pi(n,m) = least l > 0 with A(n,l) ≡ 0 and A(n,l+1) ≡ 1 (mod m), which makes the sequence
  modulo m periodic with period l.
* For an odd prime p not dividing n^2 + 4, ((n^2+4)/p) = 1 iff n^2 + 4 is a nonzero square
  modulo p.
* A proportion is the limit, as x → ∞, of the fraction of primes p ≤ x in the class that have the
  given value of z.
* Minimal fix: when n^2 + 4 is twice a square (e.g. n = 2, n^2 + 4 = 8), ((n^2+4)/p) = (2/p),
  which is -1 for every p ≡ 5 (mod 8), so that class is empty and its proportions are undefined
  (the entry's closing remark treats this case separately). The p ≡ 5 (mod 8) row is stated
  for the other n.
* All table entries are stated, including the unconjectured 0, as part of the same row.
* Python (primes below 2·10^5): for n = 1, 2, 3, 4 the observed proportions are 0.16, 0.67,
  0.17 (p ≡ 1 mod 8) and 0.50, 0, 0.50 (p ≡ 5 mod 8; empty for n = 2).
-/

namespace OMA.S_oeis_a172236

open Filter Topology

/-- Row n of the array: A(n,0) = 0, A(n,1) = 1, A(n,k) = n A(n,k-1) + A(n,k-2). -/
def A (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => n * A n (k + 1) + A n k

/-- E(n,m): the least l > 0 with m ∣ A(n,l). -/
noncomputable def E (n m : ℕ) : ℕ := sInf {l | 0 < l ∧ m ∣ A n l}

/-- pi(n,m): the Pisano period of row n modulo m. -/
noncomputable def pisano (n m : ℕ) : ℕ :=
  sInf {l | 0 < l ∧ m ∣ A n l ∧ A n (l + 1) ≡ 1 [MOD m]}

/-- z(n,m) = pi(n,m)/E(n,m). -/
noncomputable def z (n m : ℕ) : ℕ := pisano n m / E n m

/-- The odd primes p ∤ n^2+4 with ((n^2+4)/p) = 1 and p ≡ r (mod 8). -/
def Cls (n r p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ n ^ 2 + 4 ∧ IsSquare ((n ^ 2 + 4 : ℕ) : ZMod p) ∧ p % 8 = r

/-- Within the class of residue r, the proportion of primes with z(n,p) = j tends to d. -/
def Proportion (n r j : ℕ) (d : ℝ) : Prop :=
  Tendsto (fun x : ℕ => ({p | p ≤ x ∧ Cls n r p ∧ z n p = j}.ncard : ℝ) /
    ({p | p ≤ x ∧ Cls n r p}.ncard : ℝ)) atTop (𝓝 d)

theorem main : ∀ n : ℕ, 1 ≤ n →
    (Proportion n 1 1 (1 / 6) ∧ Proportion n 1 2 (2 / 3) ∧ Proportion n 1 4 (1 / 6)) ∧
    ((¬ ∃ s : ℕ, n ^ 2 + 4 = 2 * s ^ 2) →
      Proportion n 5 1 (1 / 2) ∧ Proportion n 5 2 0 ∧ Proportion n 5 4 (1 / 2)) := by
  sorry

end OMA.S_oeis_a172236
