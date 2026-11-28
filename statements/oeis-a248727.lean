import Mathlib

/-!
# A248727: A046802(x,y) --> A046802(x,y+1), transform of e.g.f. for the graded number of positroids of the totally nonnegative Grassmannians G+(k,n); enumerates faces of the stellahedra.

Source: https://oeis.org/A248727
Credit: @Solfanbtc

Claim (entry formula): the second diagonal T(n, n-1), n ≥ 1, is A052944(n) = 2^n + n - 1.
The entry records this as "changed from conjecture to fact on Nov 08 2016" (Tom Copeland, from the
interpretation as face numbers of the stellahedra) but cites no proof, so it is stated here as
the claim.

Definition (entry formula): M(n,0) = 1 and, for k ≥ 1,
M(n,k) = Σ_{i=0..k-1} C(n,i)·[(i-k)^i·(k-i+1)^(n-i) - (i-k+1)^i·(k-i)^(n-i)] (= A046802(n,k)),
computed in ℤ with 0^0 = 1; then T(0,0) = 1, T(n,0) = 1 + Σ_{k=1..n} M(n,k) for n > 0, and
T(n,j) = Σ_{k=j..n} C(k,j)·M(n,k) for j > 0. Rows are n = 0, 1, 2, ... (offset 0). A python
check: this reproduces the eight rows shown in the entry (1; 2,1; 5,5,1; 16,24,10,1; ...;
13700, ..., 134, 1), and T(n, n-1) = 2^n + n - 1 for 1 ≤ n < 40.
-/

namespace OMA.S_oeis_a248727

/-- M(n,k) = A046802(n,k). -/
def M (n k : ℕ) : ℤ :=
  if k = 0 then 1 else
    ∑ i ∈ Finset.range k, (n.choose i : ℤ) *
      (((i : ℤ) - k) ^ i * ((k : ℤ) - i + 1) ^ (n - i) - ((i : ℤ) - k + 1) ^ i * ((k : ℤ) - i) ^ (n - i))

/-- A248727 as a triangle T(n,j), 0 ≤ j ≤ n. -/
def T (n j : ℕ) : ℤ :=
  if n = 0 ∧ j = 0 then 1
  else if j = 0 then 1 + ∑ k ∈ Finset.Icc 1 n, M n k
  else ∑ k ∈ Finset.Icc j n, (k.choose j : ℤ) * M n k

theorem main : ∀ n : ℕ, 1 ≤ n → T n (n - 1) = 2 ^ n + n - 1 := by
  sorry

end OMA.S_oeis_a248727
