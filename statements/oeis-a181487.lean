import Mathlib

/-!
# A181487: Numbers k such that Sum_{d|k, d<k, d not occurring before} d > k.

Source: https://oeis.org/A181487
Credit: @Solfanbtc

Claim (entry comment, Amiram Eldar 2023, reporting a conjecture of De Koninck and Ivić): this
sequence (the S-abundant numbers) has an asymptotic density. (The entry adds that the density
"apparently" equals 0.15...; only existence is the stated conjecture.)

Definition (as in the entry's Mathematica program). The set S of non-terms is built greedily:
1 ∈ S; for k ≥ 2, k is a term when the sum of the proper divisors d of k with d ∈ S (d "not
occurring before" in this sequence) exceeds k, and otherwise k ∈ S. Since every proper divisor of
k is smaller than k, this is a well-founded recursion. A python run with this definition gives the
listed terms 12, 18, 20, 30, ..., 138 and the counts 15, 152, 1567, 15336, 154301 of terms up to
10^2, ..., 10^6 quoted in the entry.
-/

namespace OMA.S_oeis_a181487

/-- `flags n = [t(0), ..., t(n)]` with `t(k)` = "k is a term"; `t(0) = t(1) = false`. -/
def flags : ℕ → List Bool
  | 0 => [false]
  | n + 1 =>
    let l := flags n
    let k := n + 1
    l ++ [decide (1 < k ∧ k < ∑ d ∈ (Nat.properDivisors k).filter (fun d => l.getD d true = false), d)]

/-- k is a term of A181487. -/
def IsTerm (k : ℕ) : Prop := (flags k).getD k false = true

instance : DecidablePred IsTerm := fun k => by unfold IsTerm; infer_instance

theorem main :
    ∃ δ : ℝ, Filter.Tendsto
      (fun N : ℕ => (((Finset.Icc 1 N).filter IsTerm).card : ℝ) / N) Filter.atTop (nhds δ) := by
  sorry

end OMA.S_oeis_a181487
