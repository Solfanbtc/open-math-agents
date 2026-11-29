import OMAStatements.S_mo_279824

namespace OMA.P_mo_279824

open scoped commutatorElement

private lemma exists_pow_two_mul_odd : ∀ n : ℕ, n ≠ 0 → ∃ k m : ℕ, Odd m ∧ n = 2 ^ k * m := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases Nat.even_or_odd n with ⟨t, ht⟩ | hodd
    · have ht0 : t ≠ 0 := by omega
      have htl : t < n := by omega
      rcases ih t htl ht0 with ⟨k, m, hm, rfl⟩
      refine ⟨k + 1, m, hm, ?_⟩
      rw [ht, pow_succ]
      ring
    · exact ⟨0, n, hodd, by simp⟩

private lemma dihedral4_twoGen : OMA.S_mo_279824.TwoGen (DihedralGroup 4) := by
  refine ⟨DihedralGroup.r 1, DihedralGroup.sr 0, ?_⟩
  rw [eq_top_iff]
  intro x _
  have hr1 : DihedralGroup.r (1 : ZMod 4) ∈ Subgroup.closure {DihedralGroup.r 1, DihedralGroup.sr 0} :=
    Subgroup.subset_closure (by simp)
  have hsr0 : DihedralGroup.sr (0 : ZMod 4) ∈ Subgroup.closure {DihedralGroup.r 1, DihedralGroup.sr 0} :=
    Subgroup.subset_closure (by simp)
  have hrpow : ∀ n : ℕ, DihedralGroup.r (n : ZMod 4) = (DihedralGroup.r (1 : ZMod 4)) ^ n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.cast_succ, pow_succ, ← ih, DihedralGroup.r_mul_r]
  have hr : ∀ i : ZMod 4, DihedralGroup.r i ∈ Subgroup.closure {DihedralGroup.r 1, DihedralGroup.sr 0} := by
    intro i
    rw [← ZMod.natCast_zmod_val i, hrpow]
    exact Subgroup.pow_mem _ hr1 _
  cases x with
  | r i => exact hr i
  | sr i =>
    have hsr : DihedralGroup.sr i = DihedralGroup.sr (0 : ZMod 4) * DihedralGroup.r i := by
      simp [DihedralGroup.sr_mul_r]
    rw [hsr]
    exact Subgroup.mul_mem _ hsr0 (hr i)

private lemma dihedral4_r2_mem_center :
    DihedralGroup.r (2 : ZMod 4) ∈ Subgroup.center (DihedralGroup 4) := by
  rw [Subgroup.mem_center_iff]
  intro g
  cases g with
  | r i =>
    simp only [DihedralGroup.r_mul_r]
    congr 1
    ring
  | sr i =>
    simp only [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr]
    congr 1
    fin_cases i <;> decide

private lemma dihedral4_commutator_le_center :
    commutator (DihedralGroup 4) ≤ Subgroup.center (DihedralGroup 4) := by
  rw [commutator_eq_closure, Subgroup.closure_le]
  rintro _ ⟨x, y, rfl⟩
  have hxy : ⁅x, y⁆ = DihedralGroup.r (0 : ZMod 4) ∨ ⁅x, y⁆ = DihedralGroup.r (2 : ZMod 4) := by
    cases x with
    | r i =>
      cases y with
      | r j =>
        left
        simp only [commutatorElement_def, DihedralGroup.inv_r, DihedralGroup.r_mul_r]
        congr 1
        ring
      | sr j =>
        have h : ⁅DihedralGroup.r i, DihedralGroup.sr j⁆ = DihedralGroup.r (i + i) := by
          simp only [commutatorElement_def, DihedralGroup.inv_r, DihedralGroup.inv_sr,
            DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
          congr 1
          ring
        rw [h]
        fin_cases i <;> decide
    | sr i =>
      cases y with
      | r j =>
        have h : ⁅DihedralGroup.sr i, DihedralGroup.r j⁆ = DihedralGroup.r (-(j + j)) := by
          simp only [commutatorElement_def, DihedralGroup.inv_r, DihedralGroup.inv_sr,
            DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_r]
          congr 1
          ring
        rw [h]
        fin_cases j <;> decide
      | sr j =>
        have h : ⁅DihedralGroup.sr i, DihedralGroup.sr j⁆ = DihedralGroup.r ((j - i) + (j - i)) := by
          simp only [commutatorElement_def, DihedralGroup.inv_sr,
            DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_sr]
          congr 1
          ring
        rw [h]
        fin_cases i <;> fin_cases j <;> decide
  rcases hxy with h0 | h2
  · rw [h0]
    exact Subgroup.one_mem _
  · rw [h2]
    exact dihedral4_r2_mem_center

private lemma dihedral4_metabelian : OMA.S_mo_279824.Metabelian (DihedralGroup 4) := by
  change derivedSeries (DihedralGroup 4) 2 = ⊥
  rw [derivedSeries_succ, derivedSeries_one, Subgroup.commutator_eq_bot_iff_le_centralizer]
  intro x hx y hy
  exact Subgroup.mem_center_iff.mp (dihedral4_commutator_le_center hx) y

private lemma dihedral4_r2_pow_odd {k : ℕ} (hk : Odd k) :
    (DihedralGroup.r (2 : ZMod 4)) ^ k = DihedralGroup.r (2 : ZMod 4) := by
  rcases hk with ⟨t, rfl⟩
  rw [pow_succ, pow_mul]
  have hsq : (DihedralGroup.r (2 : ZMod 4)) ^ 2 = 1 := by decide
  rw [hsq, one_pow, one_mul]

private lemma dihedral4_comm_r1_sr0 :
    ⁅DihedralGroup.r (1 : ZMod 4), DihedralGroup.sr (0 : ZMod 4)⁆ = DihedralGroup.r (2 : ZMod 4) := by
  decide

private lemma no_center_free_metabelian_cover_dihedral4
    (P : Type) [Group P] [Finite P]
    (hMeta : OMA.S_mo_279824.Metabelian P)
    (hCenter : Subgroup.center P = ⊥)
    (f : P →* DihedralGroup 4) (hf : Function.Surjective f) : False := by
  classical
  let A : Subgroup P := commutator P
  have hA_comm : ∀ x y : A, x * y = y * x := by
    intro x y
    have hmem : ⁅x.1, y.1⁆ ∈ derivedSeries P 2 := by
      rw [derivedSeries_succ, derivedSeries_one]
      exact Subgroup.commutator_mem_commutator x.2 y.2
    rw [hMeta, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hmem
    exact Subtype.ext hmem
  let : CommGroup A := { (inferInstance : Group A) with mul_comm := hA_comm }
  let B := P ⧸ A
  have hB_comm : ∀ x y : B, x * y = y * x := by
    intro x y
    refine QuotientGroup.induction_on x (fun p => QuotientGroup.induction_on y (fun q => ?_))
    show QuotientGroup.mk (p * q) = QuotientGroup.mk (q * p)
    rw [QuotientGroup.eq]
    have : (p * q)⁻¹ * (q * p) = ⁅q⁻¹, p⁻¹⁆ := by
      rw [commutatorElement_def]
      group
    rw [this]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  let : CommGroup B := { (inferInstance : Group B) with mul_comm := hB_comm }
  have : Fintype A := Fintype.ofFinite A
  have : Fintype B := Fintype.ofFinite B
  -- Conjugation action of P on A, descending to B = P ⧸ A
  let conjA : P →* MulAut A :=
    { toFun := fun p =>
        { toFun := fun a => ⟨p * a.1 * p⁻¹, Subgroup.Normal.conj_mem inferInstance a.1 a.2 p⟩
          invFun := fun a => ⟨p⁻¹ * a.1 * p, by
            simpa using Subgroup.Normal.conj_mem inferInstance a.1 a.2 p⁻¹⟩
          left_inv := fun a => by ext; group
          right_inv := fun a => by ext; group
          map_mul' := fun a b => by
            ext
            simp only [Subgroup.coe_mul]
            group }
      map_one' := by ext a; simp
      map_mul' := fun p q => by
        ext a
        change p * q * a.1 * (p * q)⁻¹ = p * (q * a.1 * q⁻¹) * p⁻¹
        group }
  have hconjA_ker : ∀ p ∈ A, conjA p = 1 := by
    intro p hp
    ext a
    show p * a.1 * p⁻¹ = a.1
    have hcomm : (⟨p, hp⟩ : A) * a = a * ⟨p, hp⟩ := hA_comm ⟨p, hp⟩ a
    have hcomm' : p * a.1 = a.1 * p := congrArg Subtype.val hcomm
    rw [hcomm']
    group
  let act : B →* MulAut A := QuotientGroup.lift A conjA hconjA_ker
  -- Factor |B| = 2^k * m (m odd) and |A| = 2^r * n (n odd)
  obtain ⟨k, m, hm_odd, hB_card⟩ := exists_pow_two_mul_odd (Nat.card B) Nat.card_pos.ne'
  obtain ⟨r, n, hn_odd, hA_card⟩ := exists_pow_two_mul_odd (Nat.card A) Nat.card_pos.ne'
  -- Define H = { b : B | b ^ m = 1 } and K = { b : B | b ^ (2 ^ k) = 1 }
  let H : Subgroup B :=
    { carrier := { b : B | b ^ m = 1 }
      mul_mem' := fun {x y} hx hy => by
        change x ^ m = 1 at hx
        change y ^ m = 1 at hy
        change (x * y) ^ m = 1
        rw [mul_pow, hx, hy, one_mul]
      one_mem' := by change (1 : B) ^ m = 1; exact one_pow m
      inv_mem' := fun {x} hx => by
        change x ^ m = 1 at hx
        change x⁻¹ ^ m = 1
        rw [inv_pow, hx, inv_one] }
  let K : Subgroup B :=
    { carrier := { b : B | b ^ (2 ^ k) = 1 }
      mul_mem' := fun {x y} hx hy => by
        change x ^ (2 ^ k) = 1 at hx
        change y ^ (2 ^ k) = 1 at hy
        change (x * y) ^ (2 ^ k) = 1
        rw [mul_pow, hx, hy, one_mul]
      one_mem' := by change (1 : B) ^ (2 ^ k) = 1; exact one_pow _
      inv_mem' := fun {x} hx => by
        change x ^ (2 ^ k) = 1 at hx
        change x⁻¹ ^ (2 ^ k) = 1
        rw [inv_pow, hx, inv_one] }
  have : Fintype H := Fintype.ofFinite H
  have hH_odd : Odd (Nat.card H) := by
    by_contra hnot
    rw [Nat.not_odd_iff_even] at hnot
    have h2dvd : 2 ∣ Fintype.card H := by
      rw [← Nat.card_eq_fintype_card]
      exact even_iff_two_dvd.mp hnot
    obtain ⟨h, hh⟩ := exists_prime_orderOf_dvd_card 2 h2dvd
    have hpow : h ^ m = 1 := Subtype.ext h.2
    have hdvd : orderOf h ∣ m := orderOf_dvd_of_pow_eq_one hpow
    rw [hh] at hdvd
    exact Nat.not_even_iff_odd.mpr hm_odd (even_iff_two_dvd.mpr hdvd)
  have hHK_gen : ∀ b : B, ∃ h : H, ∃ g : K, b = h.1 * g.1 := by
    intro b
    have hcop : Nat.Coprime (2 ^ k) m := Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hm_odd)
    have hbez : ((2 ^ k : ℕ) : ℤ) * Nat.gcdA (2 ^ k) m + (m : ℤ) * Nat.gcdB (2 ^ k) m = 1 := by
      have := Nat.gcd_eq_gcd_ab (2 ^ k) m
      rw [hcop.gcd_eq_one] at this
      omega
    let hval : B := b ^ (((2 ^ k : ℕ) : ℤ) * Nat.gcdA (2 ^ k) m)
    let kval : B := b ^ ((m : ℤ) * Nat.gcdB (2 ^ k) m)
    have hhmem : hval ∈ H := by
      show hval ^ m = 1
      dsimp only [hval]
      rw [← zpow_natCast, ← zpow_mul]
      have hexp : (((2 ^ k : ℕ) : ℤ) * Nat.gcdA (2 ^ k) m) * (m : ℤ) =
          ((Nat.card B : ℕ) : ℤ) * Nat.gcdA (2 ^ k) m := by
        rw [hB_card]; push_cast; ring
      rw [hexp, zpow_mul, zpow_natCast, Nat.card_eq_fintype_card, pow_card_eq_one, one_zpow]
    have hkmem : kval ∈ K := by
      show kval ^ (2 ^ k) = 1
      dsimp only [kval]
      rw [← zpow_natCast, ← zpow_mul]
      have hexp : ((m : ℤ) * Nat.gcdB (2 ^ k) m) * ((2 ^ k : ℕ) : ℤ) =
          ((Nat.card B : ℕ) : ℤ) * Nat.gcdB (2 ^ k) m := by
        rw [hB_card]; push_cast; ring
      rw [hexp, zpow_mul, zpow_natCast, Nat.card_eq_fintype_card, pow_card_eq_one, one_zpow]
    refine ⟨⟨hval, hhmem⟩, ⟨kval, hkmem⟩, ?_⟩
    dsimp only [hval, kval]
    rw [← zpow_add, hbez, zpow_one]
  -- Pick a in A with f a = r 2
  obtain ⟨x₀, hx₀⟩ := hf (DihedralGroup.r 1)
  obtain ⟨y₀, hy₀⟩ := hf (DihedralGroup.sr 0)
  let a₀ : A := ⟨⁅x₀, y₀⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩
  have hfa₀ : f a₀.1 = DihedralGroup.r (2 : ZMod 4) := by
    show f ⁅x₀, y₀⁆ = DihedralGroup.r 2
    rw [map_commutatorElement, hx₀, hy₀]
    exact dihedral4_comm_r1_sr0
  -- f is invariant under act
  have hf_act : ∀ (b : B) (a : A), f (act b a).1 = f a.1 := by
    intro b a
    refine QuotientGroup.induction_on b (fun p => ?_)
    show f (p * a.1 * p⁻¹) = f a.1
    rw [map_mul, map_mul, map_inv]
    have hfa_comm : f a.1 ∈ commutator (DihedralGroup 4) := by
      have hmap : Subgroup.map f (commutator P) ≤ commutator (DihedralGroup 4) := by
        change Subgroup.map f ⁅⊤, ⊤⁆ ≤ ⁅⊤, ⊤⁆
        rw [Subgroup.map_commutator]
        exact Subgroup.commutator_mono le_top le_top
      exact hmap ⟨a.1, a.2, rfl⟩
    have hcenter := Subgroup.mem_center_iff.mp (dihedral4_commutator_le_center hfa_comm) (f p)
    rw [hcenter]
    group
  -- Averaging over H
  let N : A := ∏ h : H, act h.1 a₀
  have hN_fix : ∀ h₀ : H, act h₀.1 N = N := by
    intro h₀
    dsimp only [N]
    rw [map_prod]
    have hstep : ∀ h : H, act h₀.1 (act h.1 a₀) = act (h₀ * h).1 a₀ := by
      intro h
      rw [Subgroup.coe_mul, map_mul]
      rfl
    simp_rw [hstep]
    exact Equiv.prod_comp (Equiv.mulLeft h₀) (fun h : H => act h.1 a₀)
  have hfN : f N.1 = DihedralGroup.r (2 : ZMod 4) := by
    have hf_prod : ∀ s : Finset H,
        f (∏ h ∈ s, act h.1 a₀).1 = (DihedralGroup.r (2 : ZMod 4)) ^ s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert h s hns ih =>
        rw [Finset.prod_insert hns, Subgroup.coe_mul, map_mul, hf_act, hfa₀, ih,
          Finset.card_insert_of_notMem hns, pow_succ']
    dsimp only [N]
    rw [hf_prod Finset.univ, Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact dihedral4_r2_pow_odd hH_odd
  -- Take y = N ^ n, which lies in C₂ = { x : A | (∀ h : H, act h.1 x = x) ∧ x ^ (2 ^ r) = 1 }
  let y : A := N ^ n
  have hy_fix : ∀ h : H, act h.1 y = y := by
    intro h
    dsimp only [y]
    rw [map_pow, hN_fix h]
  have hy_pow : y ^ (2 ^ r) = 1 := by
    dsimp only [y]
    rw [← pow_mul, mul_comm, ← hA_card, Nat.card_eq_fintype_card, pow_card_eq_one]
  have hfy : f y.1 = DihedralGroup.r (2 : ZMod 4) := by
    dsimp only [y]
    rw [Subgroup.coe_pow, map_pow, hfN]
    exact dihedral4_r2_pow_odd hn_odd
  have hy_ne : y ≠ 1 := by
    intro hy1
    have h1 : f y.1 = 1 := by rw [hy1]; simp
    rw [hfy] at h1
    exact (by decide : DihedralGroup.r (2 : ZMod 4) ≠ 1) h1
  -- Define C₂
  let C₂ : Subgroup A :=
    { carrier := { x : A | (∀ h : H, act h.1 x = x) ∧ x ^ (2 ^ r) = 1 }
      mul_mem' := fun {u v} hu hv => by
        refine ⟨fun h => ?_, ?_⟩
        · rw [map_mul, hu.1 h, hv.1 h]
        · rw [mul_pow, hu.2, hv.2, one_mul]
      one_mem' := ⟨fun h => map_one _, one_pow _⟩
      inv_mem' := fun {u} hu => by
        refine ⟨fun h => ?_, ?_⟩
        · rw [map_inv, hu.1 h]
        · rw [inv_pow, hu.2, inv_one] }
  have hC2_pgroup : IsPGroup 2 C₂ := fun x => ⟨r, Subtype.ext x.2.2⟩
  have hK_pgroup : IsPGroup 2 K := fun g => ⟨k, Subtype.ext g.2⟩
  -- Action of K on C₂
  let : MulAction K C₂ :=
    { smul := fun g x => ⟨act g.1 x.1, by
        refine ⟨fun h => ?_, ?_⟩
        · have hcomm : h.1 * g.1 = g.1 * h.1 := mul_comm h.1 g.1
          change act h.1 (act g.1 x.1) = act g.1 x.1
          rw [← MulAut.mul_apply, ← map_mul, hcomm, map_mul, MulAut.mul_apply, x.2.1 h]
        · rw [← map_pow, x.2.2, map_one]⟩
      one_smul := fun x => Subtype.ext (by change act 1 x.1 = x.1; simp)
      mul_smul := fun g₁ g₂ x => Subtype.ext (by
        change act (g₁.1 * g₂.1) x.1 = act g₁.1 (act g₂.1 x.1)
        rw [map_mul]
        rfl) }
  -- C₂ is a nontrivial 2-group, so 2 ∣ Nat.card C₂
  have : Fintype C₂ := Fintype.ofFinite C₂
  have : Fintype (MulAction.fixedPoints K C₂) := Fintype.ofFinite _
  obtain ⟨s, hs⟩ := hC2_pgroup.exists_card_eq
  have hC2_ne_one : Nat.card C₂ ≠ 1 := by
    have hgt : 1 < Nat.card C₂ := by
      rw [Nat.card_eq_fintype_card]
      refine Fintype.one_lt_card_iff.mpr ⟨⟨y, hy_fix, hy_pow⟩, 1, ?_⟩
      intro heq
      exact hy_ne (congrArg Subtype.val heq)
    omega
  have hs_ne : s ≠ 0 := by
    intro hs0
    rw [hs0, pow_zero] at hs
    exact hC2_ne_one hs
  have h2dvd_C2 : 2 ∣ Nat.card C₂ := by
    rw [hs]
    exact dvd_pow_self 2 hs_ne
  -- By fixed point congruence for p-groups, 2 ∣ Nat.card (fixedPoints K C₂)
  have hmod := hK_pgroup.card_modEq_card_fixedPoints C₂
  have h2dvd_fix : 2 ∣ Nat.card (MulAction.fixedPoints K C₂) :=
    Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr h2dvd_C2))
  -- 1 is a fixed point, so there is another fixed point z ≠ 1
  have h1_fix : (1 : C₂) ∈ MulAction.fixedPoints K C₂ := by
    intro g
    exact Subtype.ext (by change act g.1 1 = 1; exact map_one _)
  have hfix_pos : 0 < Nat.card (MulAction.fixedPoints K C₂) := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨⟨1, h1_fix⟩⟩
  have hfix_ge2 : 2 ≤ Nat.card (MulAction.fixedPoints K C₂) :=
    Nat.le_of_dvd hfix_pos h2dvd_fix
  have hfix_gt1 : 1 < Fintype.card (MulAction.fixedPoints K C₂) := by
    rw [← Nat.card_eq_fintype_card]
    omega
  obtain ⟨z₁, z₂, hne⟩ := Fintype.one_lt_card_iff.mp hfix_gt1
  obtain ⟨z, hz_ne⟩ : ∃ z : MulAction.fixedPoints K C₂, z.1 ≠ 1 := by
    by_cases h1 : z₁.1 = 1
    · refine ⟨z₂, fun h2 => hne (Subtype.ext (h1.trans h2.symm))⟩
    · exact ⟨z₁, h1⟩
  -- z.1.1.1 is a nontrivial element of Subgroup.center P
  have hz_center : z.1.1.1 ∈ Subgroup.center P := by
    rw [Subgroup.mem_center_iff]
    intro p
    obtain ⟨h, g, hpg⟩ := hHK_gen (QuotientGroup.mk p)
    have hact_g : act g.1 z.1.1 = z.1.1 := congrArg Subtype.val (z.2 g)
    have hact_h : act h.1 z.1.1 = z.1.1 := z.1.2.1 h
    have hact_p : act (QuotientGroup.mk p) z.1.1 = z.1.1 := by
      rw [hpg, map_mul, MulAut.mul_apply, hact_g, hact_h]
    have hconj : p * z.1.1.1 * p⁻¹ = z.1.1.1 := congrArg Subtype.val hact_p
    calc p * z.1.1.1 = (p * z.1.1.1 * p⁻¹) * p := by group
      _ = z.1.1.1 * p := by rw [hconj]
  rw [hCenter, Subgroup.mem_bot] at hz_center
  exact hz_ne (Subtype.ext (Subtype.ext hz_center))

end OMA.P_mo_279824

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279824.main) := by
  intro h
  obtain ⟨P, _, hFin, _, hMeta, hCenter, f, hf⟩ :=
    h (DihedralGroup 4) OMA.P_mo_279824.dihedral4_twoGen OMA.P_mo_279824.dihedral4_metabelian
  exact OMA.P_mo_279824.no_center_free_metabelian_cover_dihedral4 P hMeta hCenter f hf
