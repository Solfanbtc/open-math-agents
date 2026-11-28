import Mathlib

/-!
# A120362: Numerators of bivariate Taylor expansion of the incomplete elliptic integral of the second kind.

Source: https://oeis.org/A120362
Credit: @Solfanbtc

`E(m, φ) = ∫_0^φ √(1 - m sin²θ) dθ = Σ_{h odd} (Σ_s t(h, s) m^s) φ^h / h!`, so
`t(h, s) = h! [φ^h m^s] E(m, φ)` (table rows `h = 1, 3, 5, ...`, columns `0 ≤ s ≤ (h-1)/2`).
Expanding `√(1 - x) = Σ_s C(1/2, s) (-x)^s` with `x = m sin²θ` and integrating term by term
gives the closed form used here:
`t(h, s) = (h-1)! (-1)^s C(1/2, s) [θ^(h-1)] (sin θ)^(2s)` for `h ≥ 1`
(Mathlib's `Ring.choose` and `PowerSeries.sin`). Recomputed in Python with exact rationals, this
gives the table rows `1; 0, -1; 0, 4, -3; 0, -16, 60, -45; ...` of the entry.

Conjectures (F. Franco, Jan 12 2016, OEIS %C), all stated with odd `h = 2r + 1`, joined by `∧`.
The two recurrences are for terms after the first column, `1 ≤ s ≤ r`.
1. `t(h, s) = -(4s² t(h-2, s) + Σ_{j=0}^{s-1} (t(h-2, j) + t(h, j)))`.
2. Version without the summation: `t(h, s) = -(4s² t(h-2, s) - (4(s-1)² - 1) t(h-2, s-1))`.
3. The initial conditions: `t(1, 0) = 1`, `t(h, 0) = 0` for `h > 1`, and `t(h, s) = 0` for odd
   `h ≤ 2s - 1`.
4. `t(h, 1) = (-1)^((h-1)/2) A000302((h-3)/2)` for `h > 1`, with `A000302(k) = 4^k`.
5. `t(h, 2) = (-1)^((h-3)/2) A115490((h-3)/2)` for `h > 3`, with `A115490(k) = (16^k - 4^k)/4`.
The last remark, `a(A000124(n)) = 0`, only restates `t(h, 0) = 0` for `h > 1` in the flattened
sequence and is covered by 3. Items 1, 2, 4 and 5 were checked in Python for `h ≤ 25`.
-/

namespace OMA.S_oeis_a120362

open PowerSeries

/-- `t(h, s) = h! [φ^h m^s] E(m, φ)`, via the closed form above (`t(0, s) = 0`). -/
noncomputable def t (h s : ℕ) : ℚ :=
  if h = 0 then 0 else
    ((h - 1).factorial : ℚ) * (-1) ^ s * Ring.choose (1 / 2 : ℚ) s *
      coeff (h - 1) ((sin ℚ) ^ (2 * s))

theorem main :
    (∀ r s : ℕ, 1 ≤ s → s ≤ r →
      t (2 * r + 1) s = -(4 * s ^ 2 * t (2 * r - 1) s +
        ∑ j ∈ Finset.range s, (t (2 * r - 1) j + t (2 * r + 1) j))) ∧
    (∀ r s : ℕ, 1 ≤ s → s ≤ r →
      t (2 * r + 1) s = -(4 * s ^ 2 * t (2 * r - 1) s -
        (4 * ((s : ℚ) - 1) ^ 2 - 1) * t (2 * r - 1) (s - 1))) ∧
    (t 1 0 = 1 ∧ (∀ r : ℕ, 1 ≤ r → t (2 * r + 1) 0 = 0) ∧
      ∀ r s : ℕ, 2 * r + 1 ≤ 2 * s - 1 → t (2 * r + 1) s = 0) ∧
    (∀ r : ℕ, 1 ≤ r → t (2 * r + 1) 1 = (-1) ^ r * 4 ^ (r - 1)) ∧
    (∀ r : ℕ, 2 ≤ r →
      t (2 * r + 1) 2 = (-1) ^ (r - 1) * ((16 : ℚ) ^ (r - 1) - 4 ^ (r - 1)) / 4) := by
  sorry

end OMA.S_oeis_a120362
