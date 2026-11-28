import Mathlib

/-!
# A249565: Number of self-avoiding walks on the truncated square tiling with n steps.

Source: https://oeis.org/A249565
Credit: @Solfanbtc

Claim (entry comment): a(n) is approximately μ^n·n^(11/32) for large n, where μ ≈ 1.80883001(6)
is the connective constant. Stated in the usual precise sense of such SAW conjectures (critical
exponent γ = 43/32, so n^(γ-1) = n^(11/32)): there are constants A > 0 and μ > 0 with
a(n) ~ A·μ^n·n^(11/32). If this holds, μ is necessarily the connective constant lim a(n)^(1/n).
The numerical value of μ is an estimate, not part of the claim.

Model of the lattice. The truncated square tiling (4.8.8) is the graph obtained from ℤ² by
replacing each vertex (x, y) by a 4-cycle of vertices (x, y, i), i ∈ ℤ/4 (i = 0, 1, 2, 3 facing
E, N, W, S), joined around the square (i ~ i ± 1), with bridges (x, y, 0) ~ (x+1, y, 2) and
(x, y, 1) ~ (x, y+1, 3). Every vertex has degree 3, with one square and two octagons around it. The
graph is vertex-transitive, so walks are counted from (0, 0, 0). An n-step self-avoiding walk is a
sequence of n+1 distinct vertices, consecutive ones adjacent. A python enumeration on this model
reproduces all 17 listed terms 1, 3, 6, 12, 22, 42, ..., 39952 (`#eval` checks n ≤ 12).
-/

namespace OMA.S_oeis_a249565

/-- Vertices of the truncated square tiling. -/
abbrev V := ℤ × ℤ × Fin 4

/-- Neighbours of a vertex. -/
def nbrs (v : V) : List V :=
  let (x, y, i) := v
  [(x, y, i + 1), (x, y, i - 1),
    if i = 0 then (x + 1, y, 2) else if i = 2 then (x - 1, y, 0)
    else if i = 1 then (x, y + 1, 3) else (x, y - 1, 1)]

/-- Number of self-avoiding continuations of `n` more steps from the last vertex `v` of a walk
that has already visited `seen`. -/
def saw : ℕ → V → List V → ℕ
  | 0, _, _ => 1
  | n + 1, v, seen => ((nbrs v).filter fun w => w ∉ seen).map (fun w => saw n w (w :: seen)) |>.sum

/-- A249565(n): self-avoiding walks of n steps from (0, 0, 0). -/
def a (n : ℕ) : ℕ := saw n (0, 0, 0) [(0, 0, 0)]

open Asymptotics in
theorem main :
    ∃ A μ : ℝ, 0 < A ∧ 0 < μ ∧
      (fun n : ℕ => (a n : ℝ)) ~[Filter.atTop] fun n => A * μ ^ n * (n : ℝ) ^ ((11 : ℝ) / 32) := by
  sorry

end OMA.S_oeis_a249565
