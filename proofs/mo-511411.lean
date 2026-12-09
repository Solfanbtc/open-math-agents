import OMAStatements.S_mo_511411

namespace OMA.S_mo_511411_Proof

open SimpleGraph

/-! ### Part 1: The Petersen graph on `Fin 10` -/

private def pAdj (u v : Fin 10) : Bool :=
  let a := u.val
  let b := v.val
  (a < 5 && b < 5 && ((a + 1) % 5 == b || (b + 1) % 5 == a)) ||
  (5 ≤ a && 5 ≤ b && ((a - 5 + 2) % 5 == b - 5 || (b - 5 + 2) % 5 == a - 5)) ||
  (a < 5 && b == a + 5) ||
  (b < 5 && a == b + 5)

private def P : SimpleGraph (Fin 10) where
  Adj u v := pAdj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel P.Adj := fun u v =>
  inferInstanceAs (Decidable (pAdj u v = true))

private lemma P_no_triangle : ∀ a b c : Fin 10, P.Adj a b → P.Adj b c → ¬ P.Adj c a := by
  decide

private lemma P_no_four_cycle :
    ∀ a b c d : Fin 10, P.Adj a b → P.Adj b c → P.Adj c d → P.Adj d a → a = c ∨ b = d := by
  decide

private lemma P_diam_le_two :
    ∀ u v : Fin 10, u = v ∨ P.Adj u v ∨ ∃ w : Fin 10, P.Adj u w ∧ P.Adj w v := by
  decide

private lemma P_three_neighbors :
    ∀ u : Fin 10, ∃ a b c : Fin 10,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ P.Adj u a ∧ P.Adj u b ∧ P.Adj u c ∧
      ∀ x : Fin 10, P.Adj u x → x = a ∨ x = b ∨ x = c := by
  decide

private lemma P_deg_eq_three : ∀ u : Fin 10, (P.neighborFinset u).card = 3 := by
  intro u
  rcases P_three_neighbors u with ⟨a, b, c, hab, hac, hbc, hua, hub, huc, hall⟩
  have hset : P.neighborFinset u = {a, b, c} := by
    ext x
    simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact hall x
    · rintro (rfl | rfl | rfl) <;> assumption
  rw [hset]
  simp [hab, hac, hbc]

private def pRotFun (u : Fin 10) : Fin 10 :=
  if h : u.val < 5 then ⟨(u.val + 1) % 5, by omega⟩
  else ⟨5 + (u.val - 5 + 1) % 5, by omega⟩

private def pRotInvFun (u : Fin 10) : Fin 10 :=
  if h : u.val < 5 then ⟨(u.val + 4) % 5, by omega⟩
  else ⟨5 + (u.val - 5 + 4) % 5, by omega⟩

private def pRot : P ≃g P where
  toFun := pRotFun
  invFun := pRotInvFun
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by decide

private def pSwapFun : Fin 10 → Fin 10
  | 0 => 5 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 7
  | 5 => 8 | 6 => 4 | 7 => 6 | 8 => 3 | 9 => 9

private def pSwapInvFun : Fin 10 → Fin 10
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 8 | 4 => 6
  | 5 => 0 | 6 => 7 | 7 => 4 | 8 => 5 | 9 => 9

private def pSwap : P ≃g P where
  toFun := pSwapFun
  invFun := pSwapInvFun
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by decide

private lemma P_transitive_from_zero (u : Fin 10) : ∃ f : P ≃g P, f 0 = u := by
  have hrot : ∀ k : Fin 5, ∃ f : P ≃g P, f 0 = ⟨k.val, by omega⟩ := by
    intro k
    fin_cases k
    · exact ⟨SimpleGraph.Iso.refl, rfl⟩
    · exact ⟨pRot, by decide⟩
    · exact ⟨pRot.trans pRot, by decide⟩
    · exact ⟨(pRot.trans pRot).trans pRot, by decide⟩
    · exact ⟨((pRot.trans pRot).trans pRot).trans pRot, by decide⟩
  have hrot_inner : ∀ k : Fin 5, ∃ g : P ≃g P, g 5 = ⟨5 + k.val, by omega⟩ := by
    intro k
    fin_cases k
    · exact ⟨SimpleGraph.Iso.refl, rfl⟩
    · exact ⟨pRot, by decide⟩
    · exact ⟨pRot.trans pRot, by decide⟩
    · exact ⟨(pRot.trans pRot).trans pRot, by decide⟩
    · exact ⟨((pRot.trans pRot).trans pRot).trans pRot, by decide⟩
  by_cases h : u.val < 5
  · obtain ⟨f, hf⟩ := hrot ⟨u.val, h⟩
    exact ⟨f, by simpa using hf⟩
  · have h5 : u.val - 5 < 5 := by omega
    obtain ⟨g, hg⟩ := hrot_inner ⟨u.val - 5, h5⟩
    refine ⟨pSwap.trans g, ?_⟩
    change g (pSwapFun 0) = u
    rw [show pSwapFun 0 = 5 from rfl, hg]
    ext
    simp only [Fin.val_mk]
    omega

private lemma P_transitive (u v : Fin 10) : ∃ f : P ≃g P, f u = v := by
  obtain ⟨fu, hfu⟩ := P_transitive_from_zero u
  obtain ⟨fv, hfv⟩ := P_transitive_from_zero v
  refine ⟨fu.symm.trans fv, ?_⟩
  change fv (fu.symm u) = v
  rw [← hfu, fu.symm_apply_apply, hfv]

/-! ### Part 2: Every involution of `P` has a fixed point -/

private lemma even_card_of_fpf_involution {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (s : Finset α) (f : α → α),
      s.card = n →
      (∀ x ∈ s, f x ∈ s) →
      (∀ x ∈ s, f (f x) = x) →
      (∀ x ∈ s, f x ≠ x) →
      Even s.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s f hcard hmem hinv hfpf
    by_cases hs : s = ∅
    · rw [hs, Finset.card_empty]
      exact ⟨0, rfl⟩
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hs
      have hfa : f a ∈ s := hmem a ha
      have hne : f a ≠ a := hfpf a ha
      let t := (s.erase a).erase (f a)
      have ht_card : t.card + 2 = s.card := by
        have h1 : f a ∈ s.erase a := Finset.mem_erase.mpr ⟨hne, hfa⟩
        have h2 : (s.erase a).card + 1 = s.card := Finset.card_erase_add_one ha
        have h3 : t.card + 1 = (s.erase a).card := Finset.card_erase_add_one h1
        omega
      have ht_sub : t ⊆ s := fun x hx =>
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
      have ht_mem : ∀ x ∈ t, f x ∈ t := by
        intro x hx
        have hxs : x ∈ s := ht_sub hx
        have hx_ne_fa : x ≠ f a := (Finset.mem_erase.mp hx).1
        have hx_ne_a : x ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem x hxs⟩⟩
        · intro hfx
          apply hx_ne_a
          calc x = f (f x) := (hinv x hxs).symm
            _ = f (f a) := by rw [hfx]
            _ = a := hinv a ha
        · intro hfx
          apply hx_ne_fa
          calc x = f (f x) := (hinv x hxs).symm
            _ = f a := by rw [hfx]
      have ht_even : Even t.card :=
        ih t.card (by omega) t f rfl ht_mem
          (fun x hx => hinv x (ht_sub hx))
          (fun x hx => hfpf x (ht_sub hx))
      rw [← ht_card]
      exact ht_even.add ⟨1, rfl⟩

private lemma P_involution_has_fixed_point (σ : Equiv.Perm (Fin 10))
    (hAdj : ∀ u v, P.Adj (σ u) (σ v) ↔ P.Adj u v)
    (hinv : ∀ u, σ (σ u) = u) :
    ∃ u : Fin 10, σ u = u := by
  by_contra hno
  push Not at hno
  -- Step 1: σ must fix some edge {a, σ a} because |E(P)| = 15 is odd.
  have hex_edge : ∃ a : Fin 10, P.Adj a (σ a) := by
    by_contra hno_edge
    push Not at hno_edge
    let f : Sym2 (Fin 10) → Sym2 (Fin 10) := Sym2.map σ
    have hmem : ∀ e ∈ P.edgeFinset, f e ∈ P.edgeFinset := by
      intro e he
      rw [mem_edgeFinset] at he ⊢
      induction e using Sym2.ind with
      | _ u v =>
        simpa [f, Sym2.map_mk] using (hAdj u v).mpr he
    have hfinv : ∀ e ∈ P.edgeFinset, f (f e) = e := by
      intro e _
      induction e using Sym2.ind with
      | _ u v =>
        simp [f, hinv]
    have hfpf : ∀ e ∈ P.edgeFinset, f e ≠ e := by
      intro e he
      rw [mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [f, Sym2.map_mk, ne_eq, Sym2.eq_iff]
        rintro (⟨hu, _⟩ | ⟨hu, hv⟩)
        · exact hno u hu
        · rw [← hu] at he
          exact hno_edge u he
    have heven : Even P.edgeFinset.card :=
      even_card_of_fpf_involution P.edgeFinset.card P.edgeFinset f rfl hmem hfinv hfpf
    have hsum : ∑ v : Fin 10, P.degree v = 2 * P.edgeFinset.card :=
      P.sum_degrees_eq_twice_card_edges
    have h30 : ∑ v : Fin 10, P.degree v = 30 := by
      have : ∀ v : Fin 10, P.degree v = 3 := fun v => by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact P_deg_eq_three v
      simp [this]
    rw [h30] at hsum
    obtain ⟨k, hk⟩ := heven
    omega
  -- Step 2: Analyze neighbors around the fixed edge {a, b} with b = σ a.
  obtain ⟨a, hab⟩ := hex_edge
  set b := σ a
  have hba : σ b = a := hinv a
  have hab_ne : a ≠ b := (hno a).symm
  -- Find the other two neighbors x1, x2 of a.
  obtain ⟨n1, n2, n3, h12, h13, h23, han1, han2, han3, ha_all⟩ := P_three_neighbors a
  have hex_x : ∃ x1 x2 : Fin 10, x1 ≠ x2 ∧ x1 ≠ b ∧ x2 ≠ b ∧
      P.Adj a x1 ∧ P.Adj a x2 ∧ ∀ w, P.Adj a w → w = b ∨ w = x1 ∨ w = x2 := by
    rcases ha_all b hab with rfl | rfl | rfl
    · exact ⟨n2, n3, h23, h12.symm, h13.symm, han2, han3, ha_all⟩
    · exact ⟨n1, n3, h13, h12, h23.symm, han1, han3, fun w hw => by
        rcases ha_all w hw with rfl | rfl | rfl <;> tauto⟩
    · exact ⟨n1, n2, h12, h13, h23, han1, han2, fun w hw => by
        rcases ha_all w hw with rfl | rfl | rfl <;> tauto⟩
  obtain ⟨x1, x2, hx12, hx1b, hx2b, hax1, hax2, ha_all⟩ := hex_x
  set y1 := σ x1
  set y2 := σ x2
  have hby1 : P.Adj b y1 := (hAdj a x1).mpr hax1
  have hby2 : P.Adj b y2 := (hAdj a x2).mpr hax2
  have hy12 : y1 ≠ y2 := fun h => hx12 (σ.injective h)
  have hax1_ne : x1 ≠ a := (P.ne_of_adj hax1).symm
  have hax2_ne : x2 ≠ a := (P.ne_of_adj hax2).symm
  have hby1_ne : y1 ≠ b := (P.ne_of_adj hby1).symm
  have hby2_ne : y2 ≠ b := (P.ne_of_adj hby2).symm
  have hy1a : y1 ≠ a := fun h => hx1b (by have h' := congrArg σ h; simpa [y1, b, hinv] using h')
  have hy2a : y2 ≠ a := fun h => hx2b (by have h' := congrArg σ h; simpa [y2, b, hinv] using h')
  have hx1y1 : x1 ≠ y1 := (hno x1).symm
  have hx2y2 : x2 ≠ y2 := (hno x2).symm
  have hx1y2 : x1 ≠ y2 := by
    intro h
    rw [h] at hax1
    exact P_no_triangle a y2 b hax1 hby2.symm hab.symm
  have hx2y1 : x2 ≠ y1 := by
    intro h
    rw [h] at hax2
    exact P_no_triangle a y1 b hax2 hby1.symm hab.symm
  -- Find the other two neighbors r1, r2 of x1 and r3, r4 of x2.
  have get_other_two : ∀ (u p : Fin 10), P.Adj u p →
      ∃ q1 q2 : Fin 10, q1 ≠ q2 ∧ q1 ≠ p ∧ q2 ≠ p ∧ P.Adj u q1 ∧ P.Adj u q2 := by
    intro u p hup
    obtain ⟨m1, m2, m3, hm12, hm13, hm23, hum1, hum2, hum3, hu_all⟩ := P_three_neighbors u
    rcases hu_all p hup with rfl | rfl | rfl
    · exact ⟨m2, m3, hm23, hm12.symm, hm13.symm, hum2, hum3⟩
    · exact ⟨m1, m3, hm13, hm12, hm23.symm, hum1, hum3⟩
    · exact ⟨m1, m2, hm12, hm13, hm23, hum1, hum2⟩
  obtain ⟨r1, r2, hr12, hr1a, hr2a, hx1r1, hx1r2⟩ := get_other_two x1 a hax1.symm
  obtain ⟨r3, r4, hr34, hr3a, hr4a, hx2r3, hx2r4⟩ := get_other_two x2 a hax2.symm
  -- Show none of r1, r2, r3, r4 lies in {a, b, x1, x2, y1, y2}.
  have not_in_six : ∀ (x r : Fin 10), (x = x1 ∨ x = x2) → P.Adj x r → r ≠ a →
      r ≠ a ∧ r ≠ b ∧ r ≠ x1 ∧ r ≠ x2 ∧ r ≠ y1 ∧ r ≠ y2 := by
    intro x r hx hxr hra
    have hax : P.Adj a x := by rcases hx with rfl | rfl <;> assumption
    refine ⟨hra, ?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl; exact P_no_triangle a x b hax hxr hab.symm
    · intro h; rw [h] at hxr
      rcases hx with hx1 | hx2
      · rw [hx1] at hxr; exact P.loopless.irrefl x1 hxr
      · rw [hx2] at hxr; exact P_no_triangle a x2 x1 hax2 hxr hax1.symm
    · intro h; rw [h] at hxr
      rcases hx with hx1 | hx2
      · rw [hx1] at hxr; exact P_no_triangle a x1 x2 hax1 hxr hax2.symm
      · rw [hx2] at hxr; exact P.loopless.irrefl x2 hxr
    · rintro rfl
      have h4 := P_no_four_cycle a x y1 b hax hxr hby1.symm hab.symm
      rcases h4 with h | h
      · exact hy1a h.symm
      · rcases hx with rfl | rfl <;> [exact hx1b h; exact hx2b h]
    · rintro rfl
      have h4 := P_no_four_cycle a x y2 b hax hxr hby2.symm hab.symm
      rcases h4 with h | h
      · exact hy2a h.symm
      · rcases hx with rfl | rfl <;> [exact hx1b h; exact hx2b h]
  have hr1_out := not_in_six x1 r1 (Or.inl rfl) hx1r1 hr1a
  have hr2_out := not_in_six x1 r2 (Or.inl rfl) hx1r2 hr2a
  have hr3_out := not_in_six x2 r3 (Or.inr rfl) hx2r3 hr3a
  have hr4_out := not_in_six x2 r4 (Or.inr rfl) hx2r4 hr4a
  -- Show {r1, r2} and {r3, r4} are disjoint.
  have hdisj : ∀ (r : Fin 10), P.Adj x1 r → P.Adj x2 r → r ≠ a → False := by
    intro r h1 h2 hra
    rcases P_no_four_cycle a x1 r x2 hax1 h1 h2.symm hax2.symm with h | h
    · exact hra h.symm
    · exact hx12 h
  have hr13 : r1 ≠ r3 := fun h => hdisj r1 hx1r1 (h ▸ hx2r3) hr1a
  have hr14 : r1 ≠ r4 := fun h => hdisj r1 hx1r1 (h ▸ hx2r4) hr1a
  have hr23 : r2 ≠ r3 := fun h => hdisj r2 hx1r2 (h ▸ hx2r3) hr2a
  have hr24 : r2 ≠ r4 := fun h => hdisj r2 hx1r2 (h ▸ hx2r4) hr2a
  -- The 10 vertices {a, b, x1, x2, y1, y2, r1, r2, r3, r4} cover Fin 10.
  let S : Finset (Fin 10) := {a, b, x1, x2, y1, y2, r1, r2, r3, r4}
  have hS_card : S.card = 10 := by
    simp only [S]
    repeat (rw [Finset.card_insert_of_notMem]; swap; simp [hab_ne, hax1_ne.symm, hax2_ne.symm,
      hy1a.symm, hy2a.symm, hby1_ne.symm, hby2_ne.symm, hx1b.symm, hx2b.symm,
      hx12, hx1y1, hx1y2, hx2y1, hx2y2, hy12,
      hr1_out.1.symm, hr1_out.2.1.symm, hr1_out.2.2.1.symm, hr1_out.2.2.2.1.symm,
      hr1_out.2.2.2.2.1.symm, hr1_out.2.2.2.2.2.symm,
      hr2_out.1.symm, hr2_out.2.1.symm, hr2_out.2.2.1.symm, hr2_out.2.2.2.1.symm,
      hr2_out.2.2.2.2.1.symm, hr2_out.2.2.2.2.2.symm,
      hr3_out.1.symm, hr3_out.2.1.symm, hr3_out.2.2.1.symm, hr3_out.2.2.2.1.symm,
      hr3_out.2.2.2.2.1.symm, hr3_out.2.2.2.2.2.symm,
      hr4_out.1.symm, hr4_out.2.1.symm, hr4_out.2.2.1.symm, hr4_out.2.2.2.1.symm,
      hr4_out.2.2.2.2.1.symm, hr4_out.2.2.2.2.2.symm,
      hr12, hr13, hr14, hr23, hr24, hr34])
    simp
  have hS_univ : S = Finset.univ :=
    Finset.eq_univ_of_card S (by simpa using hS_card)
  -- Therefore σ maps {r1, r2, r3, r4} into {r1, r2, r3, r4}.
  have hσ_in_R : ∀ r : Fin 10,
      (r ≠ a ∧ r ≠ b ∧ r ≠ x1 ∧ r ≠ x2 ∧ r ≠ y1 ∧ r ≠ y2) →
      σ r = r1 ∨ σ r = r2 ∨ σ r = r3 ∨ σ r = r4 := by
    intro r hr
    have hmem : σ r ∈ S := by rw [hS_univ]; exact Finset.mem_univ _
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h | h
    · exfalso; apply hr.2.1; calc r = σ (σ r) := (hinv r).symm
        _ = σ a := by rw [h]
    · exfalso; apply hr.1; calc r = σ (σ r) := (hinv r).symm
        _ = σ b := by rw [h]
        _ = a := hba
    · exfalso; apply hr.2.2.2.2.1; calc r = σ (σ r) := (hinv r).symm
        _ = σ x1 := by rw [h]
    · exfalso; apply hr.2.2.2.2.2; calc r = σ (σ r) := (hinv r).symm
        _ = σ x2 := by rw [h]
    · exfalso; apply hr.2.2.1; calc r = σ (σ r) := (hinv r).symm
        _ = σ y1 := by rw [h]
        _ = x1 := hinv x1
    · exfalso; apply hr.2.2.2.1; calc r = σ (σ r) := (hinv r).symm
        _ = σ y2 := by rw [h]
        _ = x2 := hinv x2
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  -- Case split on σ r1 ∈ {r1, r2, r3, r4}
  rcases hσ_in_R r1 hr1_out with h1 | h1 | h1 | h1
  · exact hno r1 h1
  · -- σ r1 = r2, so σ r2 = r1, giving 4-cycle x1 - r1 - y1 - r2 - x1
    have h2 : σ r2 = r1 := by rw [← h1, hinv]
    have hy1r2 : P.Adj y1 r2 := by simpa [y1, h1] using (hAdj x1 r1).mpr hx1r1
    have hy1r1 : P.Adj y1 r1 := by simpa [y1, h2] using (hAdj x1 r2).mpr hx1r2
    rcases P_no_four_cycle x1 r1 y1 r2 hx1r1 hy1r1.symm hy1r2 hx1r2.symm with h | h
    · exact hx1y1 h
    · exact hr12 h
  · -- σ r1 = r3, so σ r2 must be r4, giving 4-cycle x2 - r3 - y1 - r4 - x2
    have h2 : σ r2 = r4 := by
      rcases hσ_in_R r2 hr2_out with h | h | h | h
      · exfalso; apply hr23; calc r2 = σ (σ r2) := (hinv r2).symm
          _ = σ r1 := by rw [h]
          _ = r3 := h1
      · exact absurd h (hno r2)
      · exact absurd (σ.injective (h.trans h1.symm)) hr12.symm
      · exact h
    have hy1r3 : P.Adj y1 r3 := by simpa [y1, h1] using (hAdj x1 r1).mpr hx1r1
    have hy1r4 : P.Adj y1 r4 := by simpa [y1, h2] using (hAdj x1 r2).mpr hx1r2
    rcases P_no_four_cycle x2 r3 y1 r4 hx2r3 hy1r3.symm hy1r4 hx2r4.symm with h | h
    · exact hx2y1 h
    · exact hr34 h
  · -- σ r1 = r4, so σ r2 must be r3, giving 4-cycle x2 - r3 - y1 - r4 - x2
    have h2 : σ r2 = r3 := by
      rcases hσ_in_R r2 hr2_out with h | h | h | h
      · exfalso; apply hr24; calc r2 = σ (σ r2) := (hinv r2).symm
          _ = σ r1 := by rw [h]
          _ = r4 := h1
      · exact absurd h (hno r2)
      · exact h
      · exact absurd (σ.injective (h.trans h1.symm)) hr12.symm
    have hy1r4 : P.Adj y1 r4 := by simpa [y1, h1] using (hAdj x1 r1).mpr hx1r1
    have hy1r3 : P.Adj y1 r3 := by simpa [y1, h2] using (hAdj x1 r2).mpr hx1r2
    rcases P_no_four_cycle x2 r3 y1 r4 hx2r3 hy1r3.symm hy1r4 hx2r4.symm with h | h
    · exact hx2y1 h
    · exact hr34 h

/-! ### Part 3: The Cartesian product graph `G = P □ ℤ` lifted to `Type u` -/

universe u

private abbrev V := ULift.{u} (Fin 10 × ℤ)

private instance : Infinite V := by
  have : Infinite (Fin 10 × ℤ) := Prod.infinite_of_right
  exact Equiv.infinite_iff Equiv.ulift |>.mpr inferInstance

private def ZAdj (n m : ℤ) : Prop := m = n + 1 ∨ n = m + 1

private lemma ZAdj_symm {n m : ℤ} (h : ZAdj n m) : ZAdj m n := h.symm

private lemma ZAdj_irrefl (n : ℤ) : ¬ ZAdj n n := by
  unfold ZAdj; omega

private def G : SimpleGraph V.{u} where
  Adj x y :=
    (P.Adj x.down.1 y.down.1 ∧ x.down.2 = y.down.2) ∨
    (x.down.1 = y.down.1 ∧ ZAdj x.down.2 y.down.2)
  symm := ⟨by
    rintro x y (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨by
    rintro x (⟨h1, _⟩ | ⟨_, h2⟩)
    · exact P.loopless.irrefl _ h1
    · exact ZAdj_irrefl _ h2⟩

private lemma G_walk_P (u v : Fin 10) (n : ℤ) :
    ∃ p : G.{u}.Walk (ULift.up (u, n)) (ULift.up (v, n)), p.length ≤ 2 := by
  rcases P_diam_le_two u v with rfl | huv | ⟨w, huw, hwv⟩
  · exact ⟨Walk.nil, by simp⟩
  · have h1 : G.{u}.Adj (ULift.up (u, n)) (ULift.up (v, n)) := Or.inl ⟨huv, rfl⟩
    exact ⟨Walk.cons h1 Walk.nil, by simp⟩
  · have h1 : G.{u}.Adj (ULift.up (u, n)) (ULift.up (w, n)) := Or.inl ⟨huw, rfl⟩
    have h2 : G.{u}.Adj (ULift.up (w, n)) (ULift.up (v, n)) := Or.inl ⟨hwv, rfl⟩
    exact ⟨Walk.cons h1 (Walk.cons h2 Walk.nil), by simp⟩

private lemma G_walk_Z (u : Fin 10) : ∀ (d : ℕ) (n m : ℤ), Int.natAbs (n - m) = d →
    ∃ p : G.{u}.Walk (ULift.up (u, n)) (ULift.up (u, m)), p.length = d := by
  intro d
  induction d with
  | zero =>
    intro n m h
    have hnm : n = m := by omega
    subst hnm
    exact ⟨Walk.nil, rfl⟩
  | succ d ih =>
    intro n m h
    by_cases hlt : n < m
    · have hd : Int.natAbs ((n + 1) - m) = d := by omega
      obtain ⟨p, hp⟩ := ih (n + 1) m hd
      have h1 : G.{u}.Adj (ULift.up (u, n)) (ULift.up (u, n + 1)) :=
        Or.inr ⟨rfl, Or.inl rfl⟩
      exact ⟨Walk.cons h1 p, by simp [hp]⟩
    · have hgt : m < n := by omega
      have hd : Int.natAbs ((n - 1) - m) = d := by omega
      obtain ⟨p, hp⟩ := ih (n - 1) m hd
      have h1 : G.{u}.Adj (ULift.up (u, n)) (ULift.up (u, n - 1)) :=
        Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩
      exact ⟨Walk.cons h1 p, by simp [hp]⟩

private lemma G_connected : G.{u}.Connected := by
  refine ⟨fun x y => ?_⟩
  rcases x with ⟨⟨u, n⟩⟩
  rcases y with ⟨⟨v, m⟩⟩
  obtain ⟨p1, _⟩ := G_walk_P.{u} u v n
  obtain ⟨p2, _⟩ := G_walk_Z.{u} v (Int.natAbs (n - m)) n m rfl
  exact ⟨p1.append p2⟩

private lemma G_dist_le (x y : V.{u}) :
    G.{u}.dist x y ≤ 2 + Int.natAbs (x.down.2 - y.down.2) := by
  rcases x with ⟨⟨u, n⟩⟩
  rcases y with ⟨⟨v, m⟩⟩
  obtain ⟨p1, hp1⟩ := G_walk_P.{u} u v n
  obtain ⟨p2, hp2⟩ := G_walk_Z.{u} v (Int.natAbs (n - m)) n m rfl
  have hle := G.{u}.dist_le (p1.append p2)
  rw [Walk.length_append, hp2] at hle
  simp only
  omega

private lemma walk_length_ge_natAbs {x y : V.{u}} (p : G.{u}.Walk x y) :
    Int.natAbs (x.down.2 - y.down.2) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    have hstep : Int.natAbs (a.down.2 - b.down.2) ≤ 1 := by
      rcases hab with ⟨_, heq⟩ | ⟨_, h1 | h2⟩ <;> omega
    have htri : Int.natAbs (a.down.2 - c.down.2) ≤
        Int.natAbs (a.down.2 - b.down.2) + Int.natAbs (b.down.2 - c.down.2) := by
      omega
    simp only [Walk.length_cons]
    omega

private lemma G_dist_ge (x y : V.{u}) :
    Int.natAbs (x.down.2 - y.down.2) ≤ G.{u}.dist x y := by
  obtain ⟨p, hp⟩ := G_connected.{u}.exists_walk_length_eq_dist x y
  rw [← hp]
  exact walk_length_ge_natAbs p

private lemma G_locally_finite (x : V.{u}) : (G.{u}.neighborSet x).Finite := by
  rcases x with ⟨⟨u, n⟩⟩
  let S : Set V.{u} :=
    (Set.image (fun v : Fin 10 => ULift.up.{u} (v, n)) Set.univ) ∪
    {ULift.up.{u} (u, n + 1), ULift.up.{u} (u, n - 1)}
  have hS : S.Finite :=
    (Set.finite_univ.image _).union ((Set.finite_singleton _).insert _)
  refine hS.subset ?_
  intro y hy
  rcases y with ⟨⟨v, m⟩⟩
  rcases hy with ⟨_, hnm⟩ | ⟨huv, h1 | h2⟩
  · left
    exact ⟨v, Set.mem_univ _, by subst hnm; rfl⟩
  · right
    left
    subst huv; subst h1; rfl
  · right
    right
    simp only at huv h2
    subst huv
    have hm : m = n - 1 := by omega
    subst hm; rfl

private lemma G_vertex_transitive (x y : V.{u}) : ∃ g : G.{u} ≃g G.{u}, g x = y := by
  rcases x with ⟨⟨u, n⟩⟩
  rcases y with ⟨⟨v, m⟩⟩
  obtain ⟨f, hf⟩ := P_transitive u v
  let d : ℤ := m - n
  refine ⟨{
    toFun := fun p => ULift.up (f p.down.1, p.down.2 + d)
    invFun := fun p => ULift.up (f.symm p.down.1, p.down.2 - d)
    left_inv := fun ⟨⟨a, k⟩⟩ => by simp [d]
    right_inv := fun ⟨⟨a, k⟩⟩ => by simp [d]
    map_rel_iff' := by
      rintro ⟨⟨a, k⟩⟩ ⟨⟨b, l⟩⟩
      simp only [G, Equiv.coe_fn_mk, ZAdj]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2 | h2⟩)
        · exact Or.inl ⟨f.map_rel_iff.mp h1, by omega⟩
        · exact Or.inr ⟨f.injective h1, Or.inl (by omega)⟩
        · exact Or.inr ⟨f.injective h1, Or.inr (by omega)⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2 | h2⟩)
        · exact Or.inl ⟨f.map_rel_iff.mpr h1, by omega⟩
        · exact Or.inr ⟨congrArg f h1, Or.inl (by omega)⟩
        · exact Or.inr ⟨congrArg f h1, Or.inr (by omega)⟩
  }, ?_⟩
  simp [hf, d]

/-! ### Part 4: Automorphisms of `G` preserve the product decomposition -/

private def HasThreeSquareNeighbors (x y : V.{u}) : Prop :=
  ∃ z1 z2 z3 : V.{u},
    z1 ≠ z2 ∧ z1 ≠ z3 ∧ z2 ≠ z3 ∧
    (z1 ≠ y ∧ G.Adj x z1 ∧ ∃ w, w ≠ x ∧ G.Adj y w ∧ G.Adj z1 w) ∧
    (z2 ≠ y ∧ G.Adj x z2 ∧ ∃ w, w ≠ x ∧ G.Adj y w ∧ G.Adj z2 w) ∧
    (z3 ≠ y ∧ G.Adj x z3 ∧ ∃ w, w ≠ x ∧ G.Adj y w ∧ G.Adj z3 w)

private lemma hasThree_of_ZEdge (u : Fin 10) (n m : ℤ) (hnm : ZAdj n m) :
    HasThreeSquareNeighbors (ULift.up.{u} (u, n)) (ULift.up.{u} (u, m)) := by
  obtain ⟨a, b, c, hab, hac, hbc, hua, hub, huc, _⟩ := P_three_neighbors u
  refine ⟨ULift.up (a, n), ULift.up (b, n), ULift.up (c, n), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact hab (congrArg (fun p => p.down.1) h)
  · intro h; exact hac (congrArg (fun p => p.down.1) h)
  · intro h; exact hbc (congrArg (fun p => p.down.1) h)
  · refine ⟨fun h => (P.ne_of_adj hua).symm (congrArg (fun p => p.down.1) h),
      Or.inl ⟨hua, rfl⟩, ULift.up (a, m),
      fun h => (P.ne_of_adj hua).symm (congrArg (fun p => p.down.1) h),
      Or.inl ⟨hua, rfl⟩, Or.inr ⟨rfl, hnm⟩⟩
  · refine ⟨fun h => (P.ne_of_adj hub).symm (congrArg (fun p => p.down.1) h),
      Or.inl ⟨hub, rfl⟩, ULift.up (b, m),
      fun h => (P.ne_of_adj hub).symm (congrArg (fun p => p.down.1) h),
      Or.inl ⟨hub, rfl⟩, Or.inr ⟨rfl, hnm⟩⟩
  · refine ⟨fun h => (P.ne_of_adj huc).symm (congrArg (fun p => p.down.1) h),
      Or.inl ⟨huc, rfl⟩, ULift.up (c, m),
      fun h => (P.ne_of_adj huc).symm (congrArg (fun p => p.down.1) h),
      Or.inl ⟨huc, rfl⟩, Or.inr ⟨rfl, hnm⟩⟩

private lemma not_hasThree_of_PEdge (u v : Fin 10) (n : ℤ) (huv : P.Adj u v) :
    ¬ HasThreeSquareNeighbors (ULift.up.{u} (u, n)) (ULift.up.{u} (v, n)) := by
  have hsq : ∀ z : V.{u}, z ≠ ULift.up (v, n) → G.Adj (ULift.up (u, n)) z →
      (∃ w : V.{u}, w ≠ ULift.up (u, n) ∧ G.Adj (ULift.up (v, n)) w ∧ G.Adj z w) →
      z = ULift.up (u, n + 1) ∨ z = ULift.up (u, n - 1) := by
    rintro ⟨⟨zu, zn⟩⟩ hzv hxz ⟨⟨wu, wn⟩, hwx, hyw, hzw⟩
    rcases hxz with ⟨huzu, hzn⟩ | ⟨huzu, hzn | hzn⟩
    · exfalso
      simp only at huzu hzn
      subst hzn
      rcases hyw with ⟨hvwu, hwn⟩ | ⟨hvwu, hwn⟩
      · simp only at hvwu hwn
        subst hwn
        rcases hzw with ⟨hzuwu, _⟩ | ⟨_, hcontra⟩
        · simp only at hzuwu
          rcases P_no_four_cycle u v wu zu huv hvwu hzuwu.symm huzu.symm with h | h
          · exact hwx (by subst h; rfl)
          · exact hzv (by subst h; rfl)
        · exact ZAdj_irrefl _ hcontra
      · simp only at hvwu hwn
        subst hvwu
        rcases hzw with ⟨_, hcontra⟩ | ⟨hzu_eq_v, _⟩
        · simp only at hcontra
          exact ZAdj_irrefl _ (hcontra ▸ hwn)
        · simp only at hzu_eq_v
          exact hzv (by subst hzu_eq_v; rfl)
    · left; simp only at huzu hzn; subst huzu; subst hzn; rfl
    · right; simp only at huzu hzn; subst huzu
      have : zn = n - 1 := by omega
      subst this; rfl
  rintro ⟨z1, z2, z3, h12, h13, h23, ⟨hz1y, hxz1, hw1⟩, ⟨hz2y, hxz2, hw2⟩, ⟨hz3y, hxz3, hw3⟩⟩
  rcases hsq z1 hz1y hxz1 hw1 with rfl | rfl <;>
  rcases hsq z2 hz2y hxz2 hw2 with rfl | rfl <;>
  rcases hsq z3 hz3y hxz3 hw3 with rfl | rfl <;>
  first | exact h12 rfl | exact h13 rfl | exact h23 rfl

private lemma hasThree_iff_map (g : Equiv.Perm V.{u})
    (hg : ∀ x y, G.Adj (g x) (g y) ↔ G.Adj x y) (x y : V.{u}) :
    HasThreeSquareNeighbors (g x) (g y) ↔ HasThreeSquareNeighbors x y := by
  constructor
  · rintro ⟨z1, z2, z3, h12, h13, h23,
      ⟨hz1y, hxz1, w1, hw1x, hyw1, hzw1⟩,
      ⟨hz2y, hxz2, w2, hw2x, hyw2, hzw2⟩,
      ⟨hz3y, hxz3, w3, hw3x, hyw3, hzw3⟩⟩
    refine ⟨g.symm z1, g.symm z2, g.symm z3,
      fun h => h12 (g.symm.injective h),
      fun h => h13 (g.symm.injective h),
      fun h => h23 (g.symm.injective h),
      ⟨fun h => hz1y (by simpa using congrArg g h),
        (hg _ _).mp (by simpa using hxz1), g.symm w1,
        fun h => hw1x (by simpa using congrArg g h),
        (hg _ _).mp (by simpa using hyw1), (hg _ _).mp (by simpa using hzw1)⟩,
      ⟨fun h => hz2y (by simpa using congrArg g h),
        (hg _ _).mp (by simpa using hxz2), g.symm w2,
        fun h => hw2x (by simpa using congrArg g h),
        (hg _ _).mp (by simpa using hyw2), (hg _ _).mp (by simpa using hzw2)⟩,
      ⟨fun h => hz3y (by simpa using congrArg g h),
        (hg _ _).mp (by simpa using hxz3), g.symm w3,
        fun h => hw3x (by simpa using congrArg g h),
        (hg _ _).mp (by simpa using hyw3), (hg _ _).mp (by simpa using hzw3)⟩⟩
  · rintro ⟨z1, z2, z3, h12, h13, h23,
      ⟨hz1y, hxz1, w1, hw1x, hyw1, hzw1⟩,
      ⟨hz2y, hxz2, w2, hw2x, hyw2, hzw2⟩,
      ⟨hz3y, hxz3, w3, hw3x, hyw3, hzw3⟩⟩
    refine ⟨g z1, g z2, g z3,
      fun h => h12 (g.injective h),
      fun h => h13 (g.injective h),
      fun h => h23 (g.injective h),
      ⟨fun h => hz1y (g.injective h), (hg _ _).mpr hxz1, g w1,
        fun h => hw1x (g.injective h), (hg _ _).mpr hyw1, (hg _ _).mpr hzw1⟩,
      ⟨fun h => hz2y (g.injective h), (hg _ _).mpr hxz2, g w2,
        fun h => hw2x (g.injective h), (hg _ _).mpr hyw2, (hg _ _).mpr hzw2⟩,
      ⟨fun h => hz3y (g.injective h), (hg _ _).mpr hxz3, g w3,
        fun h => hw3x (g.injective h), (hg _ _).mpr hyw3, (hg _ _).mpr hzw3⟩⟩

private lemma aut_preserves_PEdge (g : Equiv.Perm V.{u})
    (hg : ∀ x y, G.Adj (g x) (g y) ↔ G.Adj x y)
    {u v : Fin 10} {n : ℤ} (huv : P.Adj u v) :
    P.Adj (g (ULift.up (u, n))).down.1 (g (ULift.up (v, n))).down.1 ∧
    (g (ULift.up (u, n))).down.2 = (g (ULift.up (v, n))).down.2 := by
  have hadj : G.Adj (g (ULift.up (u, n))) (g (ULift.up (v, n))) :=
    (hg _ _).mpr (Or.inl ⟨huv, rfl⟩)
  rcases hadj with h | ⟨h1, h2⟩
  · exact h
  · exfalso
    have h3 : HasThreeSquareNeighbors (g (ULift.up (u, n))) (g (ULift.up (v, n))) := by
      rcases hgu : g (ULift.up (u, n)) with ⟨⟨au, bu⟩⟩
      rcases hgv : g (ULift.up (v, n)) with ⟨⟨av, bv⟩⟩
      rw [hgu, hgv] at h1 h2
      simp only at h1 h2
      subst h1
      exact hasThree_of_ZEdge.{u} au bu bv h2
    exact not_hasThree_of_PEdge u v n huv ((hasThree_iff_map g hg _ _).mp h3)

private lemma aut_preserves_ZEdge (g : Equiv.Perm V.{u})
    (hg : ∀ x y, G.Adj (g x) (g y) ↔ G.Adj x y)
    {u : Fin 10} {n m : ℤ} (hnm : ZAdj n m) :
    (g (ULift.up (u, n))).down.1 = (g (ULift.up (u, m))).down.1 ∧
    ZAdj (g (ULift.up (u, n))).down.2 (g (ULift.up (u, m))).down.2 := by
  have hadj : G.Adj (g (ULift.up (u, n))) (g (ULift.up (u, m))) :=
    (hg _ _).mpr (Or.inr ⟨rfl, hnm⟩)
  rcases hadj with ⟨h1, h2⟩ | h
  · exfalso
    have h3 : HasThreeSquareNeighbors (g (ULift.up (u, n))) (g (ULift.up (u, m))) :=
      (hasThree_iff_map g hg _ _).mpr (hasThree_of_ZEdge u n m hnm)
    rcases hgn : g (ULift.up (u, n)) with ⟨⟨an, bn⟩⟩
    rcases hgm : g (ULift.up (u, m)) with ⟨⟨am, bm⟩⟩
    rw [hgn, hgm] at h1 h2 h3
    simp only at h1 h2
    subst h2
    exact not_hasThree_of_PEdge.{u} an am bn h1 h3
  · exact h

private lemma aut_snd_indep (g : Equiv.Perm V.{u})
    (hg : ∀ x y, G.Adj (g x) (g y) ↔ G.Adj x y) (u v : Fin 10) (n : ℤ) :
    (g (ULift.up (u, n))).down.2 = (g (ULift.up (v, n))).down.2 := by
  rcases P_diam_le_two u v with rfl | huv | ⟨w, huw, hwv⟩
  · rfl
  · exact (aut_preserves_PEdge g hg huv).2
  · exact (aut_preserves_PEdge g hg huw).2.trans (aut_preserves_PEdge g hg hwv).2

private lemma aut_fst_indep (g : Equiv.Perm V.{u})
    (hg : ∀ x y, G.Adj (g x) (g y) ↔ G.Adj x y) (u : Fin 10) :
    ∀ (d : ℕ) (n m : ℤ), Int.natAbs (n - m) = d →
      (g (ULift.up (u, n))).down.1 = (g (ULift.up (u, m))).down.1 := by
  intro d
  induction d with
  | zero =>
    intro n m h
    have : n = m := by omega
    subst this; rfl
  | succ d ih =>
    intro n m h
    by_cases hlt : n < m
    · have h1 := (aut_preserves_ZEdge g hg (u := u) (n := n) (m := n + 1) (Or.inl rfl)).1
      exact h1.trans (ih (n + 1) m (by omega))
    · have h1 := (aut_preserves_ZEdge g hg (u := u) (n := n) (m := n - 1) (Or.inr (by omega))).1
      exact h1.trans (ih (n - 1) m (by omega))

private lemma aut_decompose (g : Equiv.Perm V.{u})
    (hg : ∀ x y, G.Adj (g x) (g y) ↔ G.Adj x y) :
    ∃ (σ : Equiv.Perm (Fin 10)) (τ : Equiv.Perm ℤ),
      (∀ u v, P.Adj (σ u) (σ v) ↔ P.Adj u v) ∧
      (∀ n m, ZAdj (τ n) (τ m) ↔ ZAdj n m) ∧
      (∀ u n, g (ULift.up (u, n)) = ULift.up (σ u, τ n)) := by
  have hg_symm : ∀ x y, G.Adj (g.symm x) (g.symm y) ↔ G.Adj x y := by
    intro x y
    simpa using (hg (g.symm x) (g.symm y)).symm
  let σf : Fin 10 → Fin 10 := fun u => (g (ULift.up (u, 0))).down.1
  let σi : Fin 10 → Fin 10 := fun u => (g.symm (ULift.up (u, 0))).down.1
  let τf : ℤ → ℤ := fun n => (g (ULift.up (0, n))).down.2
  let τi : ℤ → ℤ := fun n => (g.symm (ULift.up (0, n))).down.2
  have hcomp : ∀ u n, g (ULift.up (u, n)) = ULift.up (σf u, τf n) := by
    intro u n
    have h1 : (g (ULift.up (u, n))).down.1 = σf u :=
      aut_fst_indep g hg u (Int.natAbs (n - 0)) n 0 rfl
    have h2 : (g (ULift.up (u, n))).down.2 = τf n :=
      aut_snd_indep g hg u 0 n
    rcases hg_eq : g (ULift.up (u, n)) with ⟨⟨a, b⟩⟩
    rw [hg_eq] at h1 h2
    simp only at h1 h2
    subst h1; subst h2; rfl
  have hcomp_symm : ∀ u n, g.symm (ULift.up (u, n)) = ULift.up (σi u, τi n) := by
    intro u n
    have h1 : (g.symm (ULift.up (u, n))).down.1 = σi u :=
      aut_fst_indep g.symm hg_symm u (Int.natAbs (n - 0)) n 0 rfl
    have h2 : (g.symm (ULift.up (u, n))).down.2 = τi n :=
      aut_snd_indep g.symm hg_symm u 0 n
    rcases hg_eq : g.symm (ULift.up (u, n)) with ⟨⟨a, b⟩⟩
    rw [hg_eq] at h1 h2
    simp only at h1 h2
    subst h1; subst h2; rfl
  let σ : Equiv.Perm (Fin 10) := {
    toFun := σf
    invFun := σi
    left_inv := fun u => by
      have h := g.symm_apply_apply (ULift.up.{u} (u, 0))
      rw [hcomp, hcomp_symm] at h
      exact congrArg (fun p => p.down.1) h
    right_inv := fun u => by
      have h := g.apply_symm_apply (ULift.up.{u} (u, 0))
      rw [hcomp_symm, hcomp] at h
      exact congrArg (fun p => p.down.1) h
  }
  let τ : Equiv.Perm ℤ := {
    toFun := τf
    invFun := τi
    left_inv := fun n => by
      have h := g.symm_apply_apply (ULift.up.{u} (0, n))
      rw [hcomp, hcomp_symm] at h
      exact congrArg (fun p => p.down.2) h
    right_inv := fun n => by
      have h := g.apply_symm_apply (ULift.up.{u} (0, n))
      rw [hcomp_symm, hcomp] at h
      exact congrArg (fun p => p.down.2) h
  }
  refine ⟨σ, τ, ?_, ?_, hcomp⟩
  · intro u v
    constructor
    · intro h
      have h' := (aut_preserves_PEdge g.symm hg_symm (n := τ 0) h).1
      rw [hcomp_symm, hcomp_symm] at h'
      have hl : ∀ x, σi (σ x) = x := σ.left_inv
      simpa [hl] using h'
    · intro h
      have h' := (aut_preserves_PEdge g hg (n := 0) h).1
      simpa [hcomp, σ] using h'
  · intro n m
    constructor
    · intro h
      have h' := (aut_preserves_ZEdge g.symm hg_symm (u := σ 0) h).2
      rw [hcomp_symm, hcomp_symm] at h'
      have hl : ∀ x, τi (τ x) = x := τ.left_inv
      simpa [hl] using h'
    · intro h
      have h' := (aut_preserves_ZEdge g hg (u := 0) h).2
      simpa [hcomp, τ] using h'

/-! ### Part 5: Automorphisms of `ℤ` fixing `0` -/

private lemma ZAut_fix_zero (τ : Equiv.Perm ℤ)
    (hτ : ∀ n m, ZAdj (τ n) (τ m) ↔ ZAdj n m) (h0 : τ 0 = 0) :
    (∀ n, τ n = n) ∨ (∀ n, τ n = -n) := by
  have h1 : ZAdj 0 (τ 1) := by
    rw [← h0]; exact (hτ 0 1).mpr (Or.inl rfl)
  have hpos_lemma : ∀ (f : Equiv.Perm ℤ),
      (∀ n m, ZAdj (f n) (f m) ↔ ZAdj n m) → f 0 = 0 → f 1 = 1 → ∀ n : ℤ, f n = n := by
    intro f hf hf0 hf1
    have hnat : ∀ k : ℕ, f k = k := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        match k with
        | 0 => exact hf0
        | 1 => exact hf1
        | m + 2 =>
          have hm1 : f (m + 1 : ℕ) = (m + 1 : ℕ) := ih (m + 1) (by omega)
          have hm0 : f (m : ℕ) = (m : ℕ) := ih m (by omega)
          have hadj : ZAdj (f (m + 1 : ℕ)) (f (m + 2 : ℕ)) :=
            (hf (m + 1 : ℕ) (m + 2 : ℕ)).mpr (Or.inl (by push_cast; ring))
          rw [hm1] at hadj
          rcases hadj with h | h
          · push_cast at h ⊢; omega
          · exfalso
            have heq : f (m + 2 : ℕ) = f (m : ℕ) := by
              rw [hm0]; push_cast at h ⊢; omega
            have := f.injective heq
            omega
    have hneg : ∀ k : ℕ, f (-(k : ℤ)) = -(k : ℤ) := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        match k with
        | 0 => simpa using hf0
        | 1 =>
          have hadj : ZAdj (f 0) (f (-1)) := (hf 0 (-1)).mpr (Or.inr (by norm_num))
          rw [hf0] at hadj
          rcases hadj with h | h
          · exfalso
            have heq : f (-1) = f 1 := by rw [hf1]; omega
            have := f.injective heq
            omega
          · push_cast; omega
        | m + 2 =>
          have hm1 : f (-((m + 1 : ℕ) : ℤ)) = -((m + 1 : ℕ) : ℤ) := ih (m + 1) (by omega)
          have hm0 : f (-(m : ℤ)) = -(m : ℤ) := ih m (by omega)
          have hadj : ZAdj (f (-((m + 1 : ℕ) : ℤ))) (f (-((m + 2 : ℕ) : ℤ))) :=
            (hf _ _).mpr (Or.inr (by push_cast; ring))
          rw [hm1] at hadj
          rcases hadj with h | h
          · exfalso
            have heq : f (-((m + 2 : ℕ) : ℤ)) = f (-(m : ℤ)) := by
              rw [hm0]; push_cast at h ⊢; omega
            have := f.injective heq
            omega
          · push_cast at h ⊢; omega
    intro n
    rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · exact hnat k
    · exact hneg k
  rcases h1 with hpos | hneg
  · left
    exact hpos_lemma τ hτ h0 (by omega)
  · right
    let negE : Equiv.Perm ℤ := Equiv.neg ℤ
    let f : Equiv.Perm ℤ := τ.trans negE
    have hf : ∀ n m, ZAdj (f n) (f m) ↔ ZAdj n m := by
      intro n m
      have hneg_adj : ∀ a b : ℤ, ZAdj (-a) (-b) ↔ ZAdj a b := by
        intro a b; unfold ZAdj; omega
      simpa [f, negE] using (hneg_adj (τ n) (τ m)).trans (hτ n m)
    have hf0 : f 0 = 0 := by simp [f, negE, h0]
    have hf1 : f 1 = 1 := by simp [f, negE]; omega
    have hfid := hpos_lemma f hf hf0 hf1
    intro n
    have := hfid n
    simp only [f, negE, Equiv.trans_apply, Equiv.neg_apply] at this
    omega

/-! ### Part 6: Group theory and the maximal 10-separated set -/

private lemma card_eq_or_two_mul_of_index_le_two {α : Type*} [Group α]
    (H G0 : Subgroup α) [Fintype H] [Fintype G0] (hle : H ≤ G0)
    (hidx : ∀ a ∈ G0, ∀ b ∈ G0, a ∉ H → b ∉ H → a⁻¹ * b ∈ H) :
    Fintype.card G0 = Fintype.card H ∨ Fintype.card G0 = 2 * Fintype.card H := by
  classical
  by_cases heq : ∀ a ∈ G0, a ∈ H
  · left
    refine Fintype.card_congr
      { toFun := fun ⟨x, hx⟩ => ⟨x, heq x hx⟩
        invFun := fun ⟨x, hx⟩ => ⟨x, hle hx⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  · right
    push Not at heq
    obtain ⟨a, haG, haH⟩ := heq
    have hbij : Fintype.card G0 = Fintype.card (H ⊕ H) := by
      refine Fintype.card_congr
        { toFun := fun ⟨x, hx⟩ =>
            if hxH : x ∈ H then Sum.inl ⟨x, hxH⟩
            else Sum.inr ⟨a⁻¹ * x, hidx a haG x hx haH hxH⟩
          invFun := fun s => match s with
            | Sum.inl ⟨x, hx⟩ => ⟨x, hle hx⟩
            | Sum.inr ⟨y, hy⟩ => ⟨a * y, G0.mul_mem haG (hle hy)⟩
          left_inv := fun ⟨x, hx⟩ => by
            by_cases hxH : x ∈ H
            · simp [hxH]
            · simp [hxH]
          right_inv := fun s => by
            cases s with
            | inl y => simp [y.2]
            | inr y =>
              have hay : a * y.1 ∉ H := by
                intro hmem
                apply haH
                have : a = (a * y.1) * y.1⁻¹ := by group
                rw [this]
                exact H.mul_mem hmem (H.inv_mem y.2)
              simp [hay] }
    rw [hbij, Fintype.card_sum, two_mul]

private lemma Z_maximal_separated (u : Fin 10) :
    Maximal (fun S : Set V.{u} =>
      S.Pairwise (fun v w => (10 : ℝ) ≤ (G.{u}.dist v w : ℝ)))
      { z : V.{u} | ∃ k : ℤ, z = ULift.up (u, 10 * k) } := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨k1, rfl⟩ _ ⟨k2, rfl⟩ hne
    have hk : k1 ≠ k2 := fun h => hne (by subst h; rfl)
    have hge : 10 ≤ Int.natAbs (10 * k1 - 10 * k2) := by omega
    have hdist0 := G_dist_ge (ULift.up.{u} (u, 10 * k1)) (ULift.up.{u} (u, 10 * k2))
    simp only at hdist0
    have hdist : 10 ≤ G.{u}.dist (ULift.up (u, 10 * k1)) (ULift.up (u, 10 * k2)) :=
      le_trans hge hdist0
    exact_mod_cast hdist
  · intro S hS hZS z hz
    rcases z with ⟨⟨w, n⟩⟩
    let k : ℤ := (n + 5) / 10
    have hrem : Int.natAbs (n - 10 * k) ≤ 5 := by
      dsimp [k]; omega
    have hdist : G.{u}.dist (ULift.up.{u} (w, n)) (ULift.up.{u} (u, 10 * k)) ≤ 7 := by
      have hle := G_dist_le (ULift.up.{u} (w, n)) (ULift.up.{u} (u, 10 * k))
      simp only at hle
      omega
    have hzk : ULift.up.{u} (u, 10 * k) ∈ S := hZS ⟨k, rfl⟩
    by_cases heq : ULift.up.{u} (w, n) = ULift.up.{u} (u, 10 * k)
    · exact ⟨k, heq⟩
    · exfalso
      have hsep : (10 : ℝ) ≤ (G.{u}.dist (ULift.up.{u} (w, n)) (ULift.up.{u} (u, 10 * k)) : ℝ) :=
        hS hz hzk heq
      have hsep_nat : 10 ≤ G.{u}.dist (ULift.up.{u} (w, n)) (ULift.up.{u} (u, 10 * k)) := by
        exact_mod_cast hsep
      omega

private lemma main_proof :
    ¬ (∀ (W : Type u) [Infinite W] (H : SimpleGraph W),
      H.Connected → (∀ x : W, (H.neighborSet x).Finite) →
      (∀ x y : W, ∃ g : H ≃g H, g x = y) →
      ∃ Γ : Subgroup (Equiv.Perm W),
        (∀ g : Equiv.Perm W, g ∈ Γ → ∀ x y : W,
          H.Adj (g x) (g y) ↔ H.Adj x y) ∧
        (∀ x y : W, ∃ g : Equiv.Perm W, g ∈ Γ ∧ g x = y) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ L : ℝ, 0 < L → ∀ Z : Set W,
          Maximal (fun S : Set W =>
            S.Pairwise (fun v w => L ≤ (H.dist v w : ℝ))) Z →
          ∀ g : Equiv.Perm W, g ∈ Γ → ∀ x : W, g x ≠ x →
            ∃ z ∈ Z, (H.dist x z : ℝ) < c * L ∧ g z ≠ z) := by
  classical
  intro hAll
  obtain ⟨Γ, hΓ_aut, hΓ_trans, c, _, hc⟩ :=
    hAll V.{u} G.{u} G_connected.{u} G_locally_finite.{u} G_vertex_transitive.{u}
  -- Define subgroups G0 and H of Equiv.Perm (Fin 10)
  let G0 : Subgroup (Equiv.Perm (Fin 10)) := {
    carrier := { σ | ∃ g ∈ Γ, ∃ τ : Equiv.Perm ℤ,
      (∀ u n, g (ULift.up (u, n)) = ULift.up (σ u, τ n)) ∧ τ 0 = 0 }
    mul_mem' := by
      rintro σ1 σ2 ⟨g1, hg1, τ1, h1, hτ1⟩ ⟨g2, hg2, τ2, h2, hτ2⟩
      refine ⟨g1 * g2, Γ.mul_mem hg1 hg2, τ1 * τ2, ?_, ?_⟩
      · intro u n
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, h2, h1]
      · simp [hτ2, hτ1]
    one_mem' := ⟨1, Γ.one_mem, 1, fun u n => rfl, rfl⟩
    inv_mem' := by
      rintro σ ⟨g, hg, τ, h, hτ⟩
      refine ⟨g⁻¹, Γ.inv_mem hg, τ⁻¹, ?_, ?_⟩
      · intro u n
        apply g.injective
        calc g (g⁻¹ (ULift.up (u, n))) = ULift.up (u, n) := g.apply_symm_apply _
          _ = ULift.up (σ (σ⁻¹ u), τ (τ⁻¹ n)) := by simp
          _ = g (ULift.up (σ⁻¹ u, τ⁻¹ n)) := (h (σ⁻¹ u) (τ⁻¹ n)).symm
      · apply τ.injective
        calc τ (τ⁻¹ 0) = 0 := τ.apply_symm_apply 0
          _ = τ 0 := hτ.symm
  }
  let H : Subgroup (Equiv.Perm (Fin 10)) := {
    carrier := { σ | ∃ g ∈ Γ, ∀ u n, g (ULift.up (u, n)) = ULift.up (σ u, n) }
    mul_mem' := by
      rintro σ1 σ2 ⟨g1, hg1, h1⟩ ⟨g2, hg2, h2⟩
      refine ⟨g1 * g2, Γ.mul_mem hg1 hg2, fun u n => ?_⟩
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, h2, h1]
    one_mem' := ⟨1, Γ.one_mem, fun u n => rfl⟩
    inv_mem' := by
      rintro σ ⟨g, hg, h⟩
      refine ⟨g⁻¹, Γ.inv_mem hg, fun u n => ?_⟩
      apply g.injective
      calc g (g⁻¹ (ULift.up (u, n))) = ULift.up (u, n) := g.apply_symm_apply _
        _ = ULift.up (σ (σ⁻¹ u), n) := by simp
        _ = g (ULift.up (σ⁻¹ u, n)) := (h (σ⁻¹ u) n).symm
  }
  have hHleG0 : H ≤ G0 := by
    rintro σ ⟨g, hg, h⟩
    exact ⟨g, hg, 1, h, rfl⟩
  have hG0_aut : ∀ σ ∈ G0, ∀ u v, P.Adj (σ u) (σ v) ↔ P.Adj u v := by
    rintro σ ⟨g, hg, τ, h, _⟩ u v
    obtain ⟨σ', τ', hσ', _, h'⟩ := aut_decompose g (hΓ_aut g hg)
    have hσ_eq : σ = σ' := by
      apply Equiv.ext
      intro w
      have hw := (h w 0).symm.trans (h' w 0)
      exact congrArg (fun p => p.down.1) hw
    rw [hσ_eq]
    exact hσ' u v
  have hG0_trans : ∀ u v : Fin 10, ∃ σ ∈ G0, σ u = v := by
    intro u v
    obtain ⟨g, hg, hgx⟩ := hΓ_trans (ULift.up (u, 0)) (ULift.up (v, 0))
    obtain ⟨σ, τ, _, _, h⟩ := aut_decompose g (hΓ_aut g hg)
    have h0 := (h u 0).symm.trans hgx
    have hσu : σ u = v := congrArg (fun p => p.down.1) h0
    have hτ0 : τ 0 = 0 := congrArg (fun p => p.down.2) h0
    exact ⟨σ, ⟨g, hg, τ, h, hτ0⟩, hσu⟩
  have hidx : ∀ a ∈ G0, ∀ b ∈ G0, a ∉ H → b ∉ H → a⁻¹ * b ∈ H := by
    rintro σ1 ⟨g1, hg1, τ1, h1, hτ1⟩ σ2 ⟨g2, hg2, τ2, h2, hτ2⟩ h1notH h2notH
    obtain ⟨σ1', τ1', _, hZ1, h1'⟩ := aut_decompose g1 (hΓ_aut g1 hg1)
    obtain ⟨σ2', τ2', _, hZ2, h2'⟩ := aut_decompose g2 (hΓ_aut g2 hg2)
    have hτ1_eq : τ1 = τ1' := by
      apply Equiv.ext
      intro n
      exact congrArg (fun p => p.down.2) ((h1 0 n).symm.trans (h1' 0 n))
    have hτ2_eq : τ2 = τ2' := by
      apply Equiv.ext
      intro n
      exact congrArg (fun p => p.down.2) ((h2 0 n).symm.trans (h2' 0 n))
    rw [← hτ1_eq] at hZ1
    rw [← hτ2_eq] at hZ2
    have hτ1_neg : ∀ n, τ1 n = -n := by
      rcases ZAut_fix_zero τ1 hZ1 hτ1 with hid | hneg
      · exfalso; apply h1notH; exact ⟨g1, hg1, fun u n => by rw [h1, hid]⟩
      · exact hneg
    have hτ2_neg : ∀ n, τ2 n = -n := by
      rcases ZAut_fix_zero τ2 hZ2 hτ2 with hid | hneg
      · exfalso; apply h2notH; exact ⟨g2, hg2, fun u n => by rw [h2, hid]⟩
      · exact hneg
    refine ⟨g1⁻¹ * g2, Γ.mul_mem (Γ.inv_mem hg1) hg2, fun u n => ?_⟩
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    apply g1.injective
    calc g1 (g1⁻¹ (g2 (ULift.up (u, n)))) = g2 (ULift.up (u, n)) := g1.apply_symm_apply _
      _ = ULift.up (σ2 u, -n) := by rw [h2, hτ2_neg]
      _ = ULift.up (σ1 (σ1⁻¹ (σ2 u)), τ1 n) := by simp [hτ1_neg]
      _ = g1 (ULift.up (σ1⁻¹ (σ2 u), n)) := (h1 (σ1⁻¹ (σ2 u)) n).symm
  -- Orbit-stabilizer: for any u : Fin 10, Fintype.card G0 = 10 * Fintype.card (stabilizer G0 u)
  have hcard_orb : ∀ u : Fin 10,
      Fintype.card G0 = 10 * Fintype.card (MulAction.stabilizer G0 u) := by
    intro u
    have horb_univ : MulAction.orbit G0 u = Set.univ := by
      ext v
      simp only [Set.mem_univ, iff_true]
      obtain ⟨σ, hσ, hσu⟩ := hG0_trans u v
      exact ⟨⟨σ, hσ⟩, hσu⟩
    have horb_card : Fintype.card (MulAction.orbit G0 u) = 10 := by
      have : Fintype.card (MulAction.orbit G0 u) = Fintype.card (Fin 10) := by
        refine Fintype.card_congr
          { toFun := fun x => x.1
            invFun := fun v => ⟨v, by rw [horb_univ]; trivial⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun _ => rfl }
      simpa using this
    have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G0 u
    rw [horb_card] at hos
    exact hos.symm
  -- 2 ∣ card G0, so G0 has an involution σ0
  have h2dvdG0 : 2 ∣ Fintype.card G0 := by
    rw [hcard_orb 0]
    exact dvd_mul_of_dvd_left (by decide : 2 ∣ 10) _
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨σ0, hσ0_ord⟩ := exists_prime_orderOf_dvd_card 2 h2dvdG0
  have hσ0_inv : ∀ u, σ0.1 (σ0.1 u) = u := by
    intro u
    have hsq : σ0 ^ 2 = 1 := by rw [← hσ0_ord]; exact pow_orderOf_eq_one σ0
    have hsq' : σ0.1 * σ0.1 = 1 := by
      have := congrArg Subtype.val hsq
      simpa [sq] using this
    exact congrArg (fun f : Equiv.Perm (Fin 10) => f u) hsq'
  obtain ⟨u0, hu0⟩ := P_involution_has_fixed_point σ0.1 (hG0_aut σ0.1 σ0.2) hσ0_inv
  -- σ0 lies in stabilizer G0 u0 and has order 2, so 2 ∣ card (stabilizer G0 u0)
  have h2dvdStab : 2 ∣ Fintype.card (MulAction.stabilizer G0 u0) := by
    let s0 : MulAction.stabilizer G0 u0 := ⟨σ0, hu0⟩
    have hs0_ord : orderOf s0 = 2 := by
      have h1 : orderOf (s0 : G0) = 2 := hσ0_ord
      rw [Subgroup.orderOf_coe] at h1
      exact h1
    rw [← hs0_ord]
    exact orderOf_dvd_card
  -- Hence 4 ∣ card G0, so 2 ∣ card H
  have h4dvdG0 : 4 ∣ Fintype.card G0 := by
    rw [hcard_orb u0]
    obtain ⟨m, hm⟩ := h2dvdStab
    rw [hm]
    exact ⟨5 * m, by ring⟩
  have h2dvdH : 2 ∣ Fintype.card H := by
    rcases card_eq_or_two_mul_of_index_le_two H G0 hHleG0 hidx with h | h
    · rw [← h]; exact dvd_trans (by decide : 2 ∣ 4) h4dvdG0
    · rw [h] at h4dvdG0
      obtain ⟨k, hk⟩ := h4dvdG0
      exact ⟨k, by omega⟩
  -- By Cauchy, H has an involution σ
  obtain ⟨σ, hσ_ord⟩ := exists_prime_orderOf_dvd_card 2 h2dvdH
  have hσ_ne : σ.1 ≠ 1 := by
    intro h1
    have : σ = 1 := Subtype.ext h1
    rw [this, orderOf_one] at hσ_ord
    omega
  have hσ_inv : ∀ u, σ.1 (σ.1 u) = u := by
    intro u
    have hsq : σ ^ 2 = 1 := by rw [← hσ_ord]; exact pow_orderOf_eq_one σ
    have hsq' : σ.1 * σ.1 = 1 := by
      have := congrArg Subtype.val hsq
      simpa [sq] using this
    exact congrArg (fun f : Equiv.Perm (Fin 10) => f u) hsq'
  have hσ_aut : ∀ u v, P.Adj (σ.1 u) (σ.1 v) ↔ P.Adj u v :=
    hG0_aut σ.1 (hHleG0 σ.2)
  obtain ⟨u, hu⟩ := P_involution_has_fixed_point σ.1 hσ_aut hσ_inv
  have hex_v : ∃ v : Fin 10, σ.1 v ≠ v := by
    by_contra h
    push Not at h
    apply hσ_ne
    exact Equiv.ext h
  obtain ⟨v, hv⟩ := hex_v
  -- Lift σ ∈ H to g ∈ Γ
  obtain ⟨g, hgΓ, hg_eq⟩ := σ.2
  have hgx : g (ULift.up.{u} (v, 0)) ≠ ULift.up.{u} (v, 0) := by
    rw [hg_eq]
    intro h
    exact hv (congrArg (fun p => p.down.1) h)
  -- Apply the assumed property to L = 10, Z = {(u, 10k)}, g, x = (v, 0)
  obtain ⟨z, ⟨k, rfl⟩, _, hgz⟩ :=
    hc 10 (by norm_num) { z : V.{u} | ∃ k : ℤ, z = ULift.up (u, 10 * k) }
      (Z_maximal_separated u) g hgΓ (ULift.up (v, 0)) hgx
  apply hgz
  rw [hg_eq, hu]

end OMA.S_mo_511411_Proof

theorem OMA.solution : type_of% @OMA.S_mo_511411.main := by
  exact OMA.S_mo_511411_Proof.main_proof

