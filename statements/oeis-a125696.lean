import Mathlib

/-!
# A125696: Number of categories with n morphisms.

Source: https://oeis.org/A125696
Credit: @Solfanbtc

Categories are counted up to isomorphism, through the arrows-only description of a finite
category whose `n` morphisms are `Fin n`: `dom f`, `cod f` are identity morphisms (the objects are
the `e` with `dom e = e`), `comp f g` ("`f` then `g`") is defined exactly when `cod f = dom g`, has
domain `dom f` and codomain `cod g`, identities are neutral and composition is associative
(`IsCat`). Two such structures are isomorphic when a permutation of `Fin n` carries `dom`, `cod`
and `comp` of one to those of the other. A058129(n) is the number of monoids of order `n` up to
isomorphism, encoded likewise on `Fin n` (`IsMon`). The number of isomorphism classes is the
number of distinct classes `{y | x ≅ y}` (`numClasses`). Small cases: `a(0) = 1` (the empty
category), `a(2) = 3` (two objects, or one of the two monoids of order 2).

Conjecture (Elijah Beregovsky, 2025, in the entry, with `a(n) ≥ A058129(n)`): `a(n) =
A058129(n) (1 + o(n))`. The intended meaning is surely `1 + o(1)`, i.e. almost all categories with
`n` morphisms are monoids (as written, `o(n)` would only say `a(n) / A058129(n) = o(n)`); stated:
`a(n) / A058129(n) → 1`.
-/

namespace OMA.S_oeis_a125696

open Filter Topology

/-- Category data on the morphism set `Fin n`. -/
structure CatStr (n : ℕ) where
  dom : Fin n → Fin n
  cod : Fin n → Fin n
  comp : Fin n → Fin n → Option (Fin n)

/-- The category axioms (arrows-only form). -/
def IsCat {n : ℕ} (C : CatStr n) : Prop :=
  (∀ f, C.dom (C.dom f) = C.dom f ∧ C.cod (C.dom f) = C.dom f ∧
      C.dom (C.cod f) = C.cod f ∧ C.cod (C.cod f) = C.cod f) ∧
  (∀ f g, (C.comp f g).isSome ↔ C.cod f = C.dom g) ∧
  (∀ f g h, C.comp f g = some h → C.dom h = C.dom f ∧ C.cod h = C.cod g) ∧
  (∀ f, C.comp (C.dom f) f = some f ∧ C.comp f (C.cod f) = some f) ∧
  (∀ f g h fg gh, C.comp f g = some fg → C.comp g h = some gh → C.comp fg h = C.comp f gh)

/-- Isomorphism of category data. -/
def CatIso {n : ℕ} (C D : CatStr n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), (∀ f, D.dom (σ f) = σ (C.dom f)) ∧ (∀ f, D.cod (σ f) = σ (C.cod f)) ∧
    ∀ f g, D.comp (σ f) (σ g) = (C.comp f g).map σ

/-- Monoid data on `Fin n`. -/
structure MonStr (n : ℕ) where
  mul : Fin n → Fin n → Fin n
  one : Fin n

/-- The monoid axioms. -/
def IsMon {n : ℕ} (M : MonStr n) : Prop :=
  (∀ a b c, M.mul (M.mul a b) c = M.mul a (M.mul b c)) ∧ ∀ a, M.mul M.one a = a ∧ M.mul a M.one = a

/-- Isomorphism of monoid data. -/
def MonIso {n : ℕ} (M N : MonStr n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), σ M.one = N.one ∧ ∀ a b, σ (M.mul a b) = N.mul (σ a) (σ b)

/-- The number of classes `{y | R x y}` of a relation on the elements of `X`. -/
noncomputable def numClasses {α : Type} (X : Set α) (R : α → α → Prop) : ℕ :=
  (Set.range fun x : X => {y : α | y ∈ X ∧ R x y}).ncard

/-- A125696: categories with `n` morphisms, up to isomorphism. -/
noncomputable def a (n : ℕ) : ℕ := numClasses {C : CatStr n | IsCat C} CatIso

/-- A058129: monoids of order `n`, up to isomorphism. -/
noncomputable def monoids (n : ℕ) : ℕ := numClasses {M : MonStr n | IsMon M} MonIso

/-- Almost all categories with `n` morphisms are monoids. -/
theorem main : Tendsto (fun n : ℕ => (a n : ℝ) / monoids n) atTop (𝓝 1) := by
  sorry

end OMA.S_oeis_a125696
