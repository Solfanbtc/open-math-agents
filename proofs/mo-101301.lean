import OMAStatements.S_mo_101301

namespace OMA.S_mo_101301_Proof

open MeasureTheory Set
open scoped Topology Pointwise ComplexOrder

private lemma exists_admissible {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] [LocallyCompactSpace G] {C : Set G}
    (hC0 : C ∈ 𝓝 (0 : G)) : ∃ K : Set G, OMA.S_mo_101301.Admissible C K := by
  have hpre : (fun p : G × G => p.1 + p.2) ⁻¹' C ∈ 𝓝 ((0 : G), (0 : G)) := by
    have h0 : (0 : G) + 0 = 0 := add_zero 0
    exact (continuous_add.continuousAt).preimage_mem_nhds (by rwa [h0])
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
  rcases hpre with ⟨U₁, hU₁, U₂, hU₂, hU12⟩
  have hU_mem : U₁ ∩ U₂ ∈ 𝓝 (0 : G) := Filter.inter_mem hU₁ hU₂
  have h0_int : (0 : G) ∈ interior (U₁ ∩ U₂) := mem_interior_iff_mem_nhds.mpr hU_mem
  rcases exists_compact_subset isOpen_interior h0_int with ⟨K₀, hK₀_comp, hK₀_int, hK₀_sub⟩
  have hK₀_nhds : K₀ ∈ 𝓝 (0 : G) := mem_interior_iff_mem_nhds.mp hK₀_int
  refine ⟨K₀ ∩ -K₀, ?_, ?_, ?_, ?_, ?_⟩
  · exact hK₀_comp.inter_right hK₀_comp.neg.isClosed
  · have hneg_nhds : -K₀ ∈ 𝓝 (0 : G) := by
      have h1 : (fun x : G => -x) ⁻¹' K₀ ∈ 𝓝 (0 : G) :=
        continuous_neg.continuousAt.preimage_mem_nhds (by simpa using hK₀_nhds)
      have h2 : (fun x : G => -x) ⁻¹' K₀ = -K₀ := by
        ext x
        simp
      rwa [h2] at h1
    exact Filter.inter_mem hK₀_nhds hneg_nhds
  · ext x
    simp [and_comm]
  · intro x hx
    have h0K : (0 : G) ∈ K₀ ∩ -K₀ :=
      ⟨mem_of_mem_nhds hK₀_nhds, by simpa using mem_of_mem_nhds hK₀_nhds⟩
    have hxU : x ∈ U₁ ∩ U₂ := interior_subset (hK₀_sub hx.1)
    have h0U : (0 : G) ∈ U₁ ∩ U₂ := interior_subset (hK₀_sub h0K.1)
    have hmem : (x, (0 : G)) ∈ U₁ ×ˢ U₂ := ⟨hxU.1, h0U.2⟩
    simpa using hU12 hmem
  · rintro z ⟨a, ha, b, hb, rfl⟩
    have haU : a ∈ U₁ ∩ U₂ := interior_subset (hK₀_sub ha.1)
    have hbU : b ∈ U₁ ∩ U₂ := interior_subset (hK₀_sub hb.1)
    have hmem : (a, b) ∈ U₁ ×ˢ U₂ := ⟨haU.1, hbU.2⟩
    exact hU12 hmem

open Classical in
private lemma exists_nhds_zero_vadd_subset {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {K U : Set G} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ V ∈ 𝓝 (0 : G), ∀ y ∈ V, y +ᵥ K ⊆ U := by
  have hex : ∀ k ∈ K, ∃ V ∈ 𝓝 (0 : G), ∃ W ∈ 𝓝 k, ∀ a ∈ V, ∀ b ∈ W, a + b ∈ U := by
    intro k hk
    have hpre : (fun p : G × G => p.1 + p.2) ⁻¹' U ∈ 𝓝 ((0 : G), k) :=
      continuous_add.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds (hKU hk))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
    rcases hpre with ⟨V, hV, W, hW, hVW⟩
    exact ⟨V, hV, W, hW, fun a ha b hb => hVW (show (a, b) ∈ V ×ˢ W from ⟨ha, hb⟩)⟩
  choose V hV W hW hVW using hex
  let W' : G → Set G := fun k => if hk : k ∈ K then W k hk else Set.univ
  have hW' : ∀ k ∈ K, W' k ∈ 𝓝 k := fun k hk => by simp [W', hk, hW k hk]
  rcases hK.elim_nhds_subcover W' hW' with ⟨s, hsK, hs_cov⟩
  refine ⟨⋂ k ∈ s, if hk : k ∈ K then V k hk else Set.univ, ?_, ?_⟩
  · refine (Filter.biInter_finset_mem s).mpr ?_
    intro k hk
    have hkK : k ∈ K := hsK k hk
    simp [hkK, hV k hkK]
  · intro y hy z hz
    rcases hz with ⟨k, hk, rfl⟩
    have hk_cov : k ∈ ⋃ i ∈ s, W' i := hs_cov hk
    simp only [Set.mem_iUnion] at hk_cov
    rcases hk_cov with ⟨i, hi, hki⟩
    have hiK : i ∈ K := hsK i hi
    have hyi : y ∈ V i hiK := by
      have hy' := Set.mem_iInter₂.mp hy i hi
      simpa [hiK] using hy'
    have hki' : k ∈ W i hiK := by simpa [W', hiK] using hki
    exact hVW i hiK y hyi k hki'

private lemma mem_vadd_iff_sub_mem {G : Type*} [AddCommGroup G] {K : Set G}
    (hKneg : -K = K) (x t : G) : t ∈ x +ᵥ K ↔ x - t ∈ K := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    simp only [vadd_eq_add]
    have h1 : x - (x + k) = -k := by abel
    rw [h1, ← hKneg]
    exact Set.neg_mem_neg.mpr hk
  · intro h
    refine ⟨-(x - t), ?_, ?_⟩
    · rw [← hKneg]
      exact Set.neg_mem_neg.mpr h
    · simp only [vadd_eq_add]
      abel

private lemma indicatorConvolution_eq_measure {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) {C K : Set G} (hK : OMA.S_mo_101301.Admissible C K) (x : G) :
    OMA.S_mo_101301.indicatorConvolution μ K x = ((μ (K ∩ (x +ᵥ K))).toReal : ℂ) := by
  unfold OMA.S_mo_101301.indicatorConvolution MeasureTheory.convolution
  have hfun : (fun t =>
      (ContinuousLinearMap.mul ℂ ℂ) (K.indicator (fun _ => (1 : ℂ)) t)
        (K.indicator (fun _ => (1 : ℂ)) (x - t))) =
      (K ∩ (x +ᵥ K)).indicator (fun _ => (1 : ℂ)) := by
    ext t
    simp only [ContinuousLinearMap.mul_apply', Set.indicator]
    by_cases ht : t ∈ K <;> by_cases hxt : x - t ∈ K
    · have hmem : t ∈ K ∩ (x +ᵥ K) := ⟨ht, (mem_vadd_iff_sub_mem hK.2.2.1 x t).mpr hxt⟩
      simp [ht, hxt, hmem]
    · have hmem : t ∉ K ∩ (x +ᵥ K) := fun h => hxt ((mem_vadd_iff_sub_mem hK.2.2.1 x t).mp h.2)
      simp [ht, hxt, hmem]
    · have hmem : t ∉ K ∩ (x +ᵥ K) := fun h => ht h.1
      simp [ht, hxt, hmem]
    · have hmem : t ∉ K ∩ (x +ᵥ K) := fun h => ht h.1
      simp [ht, hxt, hmem]
  rw [hfun]
  have hmeas : MeasurableSet (K ∩ (x +ᵥ K)) := by
    have hKc : IsClosed K := hK.1.isClosed
    have hxKc : IsClosed (x +ᵥ K) := (hK.1.image (continuous_const_add x)).isClosed
    exact (hKc.inter hxKc).measurableSet
  rw [MeasureTheory.integral_indicator_const (1 : ℂ) hmeas]
  simp [Complex.real_smul, Measure.real_def]

private lemma measure_vadd_sdiff_vadd {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsAddHaarMeasure] (K : Set G) (a b : G) :
    μ ((a +ᵥ K) \ (b +ᵥ K)) = μ (((a - b) +ᵥ K) \ K) := by
  have hset : (a +ᵥ K) \ (b +ᵥ K) = (fun t => (-b) + t) ⁻¹' (((a - b) +ᵥ K) \ K) := by
    ext t
    simp only [Set.mem_sdiff, Set.mem_preimage, Set.mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨⟨k, hk, rfl⟩, hnb⟩
      refine ⟨⟨k, hk, by abel⟩, fun h => hnb ⟨(-b) + (a + k), h, by abel⟩⟩
    · rintro ⟨⟨k, hk, hk_eq⟩, hnk⟩
      refine ⟨⟨k, hk, ?_⟩, ?_⟩
      · have : t = b + (-b + t) := by abel
        rw [this, ← hk_eq]
        abel
      · rintro ⟨k', hk', rfl⟩
        apply hnk
        have : -b + (b + k') = k' := by abel
        rwa [this]
  rw [hset, MeasureTheory.measure_preimage_add]

private lemma continuous_indicatorConvolution {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular] {C K : Set G}
    (hK : OMA.S_mo_101301.Admissible C K) :
    Continuous (OMA.S_mo_101301.indicatorConvolution μ K) := by
  have heq : OMA.S_mo_101301.indicatorConvolution μ K =
      fun x => ((μ (K ∩ (x +ᵥ K))).toReal : ℂ) := by
    ext x
    exact indicatorConvolution_eq_measure μ hK x
  rw [heq]
  refine Complex.continuous_ofReal.comp ?_
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hKm : MeasurableSet K := hK.1.isClosed.measurableSet
  have hKfin : μ K ≠ ⊤ := hK.1.measure_lt_top.ne
  have hε_ne : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  rcases hKm.exists_isOpen_sdiff_lt hKfin hε_ne with ⟨U, hKU, hUo, hUfin, hUdiff⟩
  rcases exists_nhds_zero_vadd_subset hK.1 hUo hKU with ⟨V, hV, hVsub⟩
  have hVneg : -V ∈ 𝓝 (0 : G) := by
    have h1 : (fun x : G => -x) ⁻¹' V ∈ 𝓝 (0 : G) :=
      continuous_neg.continuousAt.preimage_mem_nhds (by simpa using hV)
    have h2 : (fun x : G => -x) ⁻¹' V = -V := by
      ext x
      simp
    rwa [h2] at h1
  have hV' : V ∩ -V ∈ 𝓝 (0 : G) := Filter.inter_mem hV hVneg
  have hnhds : (fun x : G => x - x₀) ⁻¹' (V ∩ -V) ∈ 𝓝 x₀ :=
    (continuous_sub_right x₀).continuousAt.preimage_mem_nhds (by simpa using hV')
  filter_upwards [hnhds] with x hx
  have hxy : x - x₀ ∈ V := hx.1
  have hyx : x₀ - x ∈ V := by
    have h1 : -(x - x₀) ∈ V := by simpa using hx.2
    simpa [neg_sub] using h1
  have hAfin : μ (K ∩ (x +ᵥ K)) ≠ ⊤ :=
    (ne_top_of_le_ne_top hKfin (measure_mono Set.inter_subset_left))
  have hBfin : μ (K ∩ (x₀ +ᵥ K)) ≠ ⊤ :=
    (ne_top_of_le_ne_top hKfin (measure_mono Set.inter_subset_left))
  have hDfin : μ (U \ K) ≠ ⊤ :=
    (ne_top_of_le_ne_top hUfin.ne (measure_mono Set.sdiff_subset))
  have hAB : μ (K ∩ (x +ᵥ K)) ≤ μ (K ∩ (x₀ +ᵥ K)) + μ (U \ K) := by
    have hsub1 : K ∩ (x +ᵥ K) ⊆ (K ∩ (x₀ +ᵥ K)) ∪ ((x +ᵥ K) \ (x₀ +ᵥ K)) := by
      intro t ht
      by_cases ht0 : t ∈ x₀ +ᵥ K
      · exact Or.inl ⟨ht.1, ht0⟩
      · exact Or.inr ⟨ht.2, ht0⟩
    calc μ (K ∩ (x +ᵥ K))
        ≤ μ ((K ∩ (x₀ +ᵥ K)) ∪ ((x +ᵥ K) \ (x₀ +ᵥ K))) := measure_mono hsub1
      _ ≤ μ (K ∩ (x₀ +ᵥ K)) + μ ((x +ᵥ K) \ (x₀ +ᵥ K)) := measure_union_le _ _
      _ = μ (K ∩ (x₀ +ᵥ K)) + μ (((x - x₀) +ᵥ K) \ K) := by rw [measure_vadd_sdiff_vadd]
      _ ≤ μ (K ∩ (x₀ +ᵥ K)) + μ (U \ K) :=
          add_le_add le_rfl (measure_mono (Set.sdiff_subset_sdiff_left (hVsub _ hxy)))
  have hBA : μ (K ∩ (x₀ +ᵥ K)) ≤ μ (K ∩ (x +ᵥ K)) + μ (U \ K) := by
    have hsub2 : K ∩ (x₀ +ᵥ K) ⊆ (K ∩ (x +ᵥ K)) ∪ ((x₀ +ᵥ K) \ (x +ᵥ K)) := by
      intro t ht
      by_cases ht1 : t ∈ x +ᵥ K
      · exact Or.inl ⟨ht.1, ht1⟩
      · exact Or.inr ⟨ht.2, ht1⟩
    calc μ (K ∩ (x₀ +ᵥ K))
        ≤ μ ((K ∩ (x +ᵥ K)) ∪ ((x₀ +ᵥ K) \ (x +ᵥ K))) := measure_mono hsub2
      _ ≤ μ (K ∩ (x +ᵥ K)) + μ ((x₀ +ᵥ K) \ (x +ᵥ K)) := measure_union_le _ _
      _ = μ (K ∩ (x +ᵥ K)) + μ (((x₀ - x) +ᵥ K) \ K) := by rw [measure_vadd_sdiff_vadd]
      _ ≤ μ (K ∩ (x +ᵥ K)) + μ (U \ K) :=
          add_le_add le_rfl (measure_mono (Set.sdiff_subset_sdiff_left (hVsub _ hyx)))
  have hAB_r : (μ (K ∩ (x +ᵥ K))).toReal ≤ (μ (K ∩ (x₀ +ᵥ K))).toReal + (μ (U \ K)).toReal := by
    rw [← ENNReal.toReal_add hBfin hDfin]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hBfin, hDfin⟩) hAB
  have hBA_r : (μ (K ∩ (x₀ +ᵥ K))).toReal ≤ (μ (K ∩ (x +ᵥ K))).toReal + (μ (U \ K)).toReal := by
    rw [← ENNReal.toReal_add hAfin hDfin]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hAfin, hDfin⟩) hBA
  have hD_lt : (μ (U \ K)).toReal < ε := by
    have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hUdiff
    rwa [ENNReal.toReal_ofReal hε.le] at h1
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma indicatorConvolution_eq_inner {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsAddHaarMeasure] {C K : Set G} (hK : OMA.S_mo_101301.Admissible C K)
    (a b : G) :
    OMA.S_mo_101301.indicatorConvolution μ K (b - a) =
      ∫ u, star (K.indicator (fun _ => (1 : ℂ)) (u - a)) *
        K.indicator (fun _ => (1 : ℂ)) (u - b) ∂μ := by
  unfold OMA.S_mo_101301.indicatorConvolution MeasureTheory.convolution
  have hshift := MeasureTheory.integral_sub_right_eq_self
    (fun t => (ContinuousLinearMap.mul ℂ ℂ) (K.indicator (fun _ => (1 : ℂ)) t)
      (K.indicator (fun _ => (1 : ℂ)) (b - a - t))) a (μ := μ)
  rw [← hshift]
  congr 1
  ext u
  simp only [ContinuousLinearMap.mul_apply']
  have hsub : b - a - (u - a) = -(u - b) := by abel
  rw [hsub]
  have hneg : K.indicator (fun _ => (1 : ℂ)) (-(u - b)) = K.indicator (fun _ => (1 : ℂ)) (u - b) := by
    have hiff : -(u - b) ∈ K ↔ u - b ∈ K := by
      constructor
      · intro h
        have h1 : -(-(u - b)) ∈ -K := Set.neg_mem_neg.mpr h
        simpa [hK.2.2.1] using h1
      · intro h
        rw [← hK.2.2.1]
        exact Set.neg_mem_neg.mpr h
    by_cases h : u - b ∈ K
    · rw [Set.indicator_of_mem (hiff.mpr h), Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem (mt hiff.mp h), Set.indicator_of_notMem h]
  have hstar : star (K.indicator (fun _ => (1 : ℂ)) (u - a)) =
      K.indicator (fun _ => (1 : ℂ)) (u - a) := by
    by_cases h : u - a ∈ K <;> simp [Set.indicator, h]
  rw [hneg, hstar]

private lemma integrable_star_mul_indicator {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsAddHaarMeasure] {C K : Set G} (hK : OMA.S_mo_101301.Admissible C K)
    (a b : G) :
    Integrable (fun u => star (K.indicator (fun _ => (1 : ℂ)) (u - a)) *
      K.indicator (fun _ => (1 : ℂ)) (u - b)) μ := by
  have hfun : (fun u => star (K.indicator (fun _ => (1 : ℂ)) (u - a)) *
      K.indicator (fun _ => (1 : ℂ)) (u - b)) =
      ((a +ᵥ K) ∩ (b +ᵥ K)).indicator (fun _ => (1 : ℂ)) := by
    ext u
    have ha : u - a ∈ K ↔ u ∈ a +ᵥ K := by
      constructor
      · intro h; exact ⟨u - a, h, by simp only [vadd_eq_add]; abel⟩
      · rintro ⟨k, hk, rfl⟩; simp only [vadd_eq_add]; simpa using hk
    have hb : u - b ∈ K ↔ u ∈ b +ᵥ K := by
      constructor
      · intro h; exact ⟨u - b, h, by simp only [vadd_eq_add]; abel⟩
      · rintro ⟨k, hk, rfl⟩; simp only [vadd_eq_add]; simpa using hk
    by_cases h1 : u - a ∈ K <;> by_cases h2 : u - b ∈ K <;>
      simp [Set.indicator, h1, h2, ← ha, ← hb]
  rw [hfun]
  have hcomp : IsCompact ((a +ᵥ K) ∩ (b +ᵥ K)) :=
    (hK.1.image (continuous_const_add a)).inter_right
      (hK.1.image (continuous_const_add b)).isClosed
  rw [integrable_indicator_iff hcomp.isClosed.measurableSet]
  exact integrableOn_const hcomp.measure_lt_top.ne

private lemma posSemidef_indicatorConvolution {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsAddHaarMeasure] {C K : Set G} (hK : OMA.S_mo_101301.Admissible C K)
    (n : ℕ) (x : Fin n → G) :
    Matrix.PosSemidef
      (fun i j => OMA.S_mo_101301.indicatorConvolution μ K (x j - x i) :
        Matrix (Fin n) (Fin n) ℂ) := by
  let f : G → ℂ := K.indicator (fun _ => (1 : ℂ))
  refine ⟨?_, ?_⟩
  · change (fun i j => star (OMA.S_mo_101301.indicatorConvolution μ K (x i - x j))) =
      (fun i j => OMA.S_mo_101301.indicatorConvolution μ K (x j - x i))
    funext i j
    rw [indicatorConvolution_eq_inner μ hK (x j) (x i),
      indicatorConvolution_eq_inner μ hK (x i) (x j)]
    rw [Complex.star_def, ← integral_conj]
    congr 1
    ext u
    simp [mul_comm]
  · intro v
    have hsum : (v.sum fun i vi => v.sum fun j vj =>
        star vi * OMA.S_mo_101301.indicatorConvolution μ K (x j - x i) * vj) =
        ∫ u, Complex.ofReal (‖v.sum fun i vi => vi * f (u - x i)‖ ^ 2) ∂μ := by
      have hterm : ∀ i j : Fin n,
          star (v i) * OMA.S_mo_101301.indicatorConvolution μ K (x j - x i) * v j =
            ∫ u, star (v i) * (star (f (u - x i)) * f (u - x j)) * v j ∂μ := by
        intro i j
        rw [indicatorConvolution_eq_inner μ hK (x i) (x j), ← integral_const_mul,
          ← integral_mul_const]
      simp only [Finsupp.sum]
      calc ∑ i ∈ v.support, ∑ j ∈ v.support,
              star (v i) * OMA.S_mo_101301.indicatorConvolution μ K (x j - x i) * v j
          = ∑ i ∈ v.support, ∑ j ∈ v.support,
              ∫ u, star (v i) * (star (f (u - x i)) * f (u - x j)) * v j ∂μ := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
        _ = ∑ i ∈ v.support,
              ∫ u, ∑ j ∈ v.support,
                star (v i) * (star (f (u - x i)) * f (u - x j)) * v j ∂μ := by
            refine Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => ?_).symm
            exact ((integrable_star_mul_indicator μ hK (x i) (x j)).const_mul _).mul_const _
        _ = ∫ u, ∑ i ∈ v.support, ∑ j ∈ v.support,
              star (v i) * (star (f (u - x i)) * f (u - x j)) * v j ∂μ := by
            refine (integral_finsetSum _ fun i _ => ?_).symm
            exact integrable_finsetSum _ fun j _ =>
              ((integrable_star_mul_indicator μ hK (x i) (x j)).const_mul _).mul_const _
        _ = ∫ u, Complex.ofReal (‖∑ i ∈ v.support, v i * f (u - x i)‖ ^ 2) ∂μ := by
            congr 1
            ext u
            change ∑ i ∈ v.support, ∑ j ∈ v.support,
                star (v i) * (star (f (u - x i)) * f (u - x j)) * v j =
              ((‖∑ i ∈ v.support, v i * f (u - x i)‖ ^ 2 : ℝ) : ℂ)
            push_cast
            rw [← Complex.conj_mul', map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [map_mul, Complex.star_def]
            ring
    have hre : (∫ u, Complex.ofReal (‖v.sum fun i vi => vi * f (u - x i)‖ ^ 2) ∂μ) =
        Complex.ofReal (∫ u, ‖v.sum fun i vi => vi * f (u - x i)‖ ^ 2 ∂μ) :=
      integral_ofReal
    rw [hsum, hre, Complex.le_def]
    exact ⟨by simpa using integral_nonneg fun u => sq_nonneg _, by simp⟩

private lemma qualifies_indicatorConvolution {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular] {C K : Set G}
    (hC : IsCompact C) (hK : OMA.S_mo_101301.Admissible C K) :
    OMA.S_mo_101301.Qualifies μ C (OMA.S_mo_101301.indicatorConvolution μ K) := by
  have hcont : Continuous (OMA.S_mo_101301.indicatorConvolution μ K) :=
    continuous_indicatorConvolution μ hK
  have hsupp : Function.support (OMA.S_mo_101301.indicatorConvolution μ K) ⊆ C := by
    intro x hx
    rw [Function.mem_support, indicatorConvolution_eq_measure μ hK x] at hx
    have hne : (K ∩ (x +ᵥ K)).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty] at hx
      simp at hx
    rcases hne with ⟨t, htK, htxK⟩
    have hxt : x - t ∈ K := (mem_vadd_iff_sub_mem hK.2.2.1 x t).mp htxK
    have hxKK : x ∈ K + K := ⟨t, htK, x - t, hxt, by abel⟩
    exact hK.2.2.2.2 hxKK
  have htsupp : tsupport (OMA.S_mo_101301.indicatorConvolution μ K) ⊆ C :=
    closure_minimal hsupp hC.isClosed
  refine ⟨hcont, ?_, ?_, ?_, htsupp, posSemidef_indicatorConvolution μ hK⟩
  · rw [indicatorConvolution_eq_measure μ hK 0]
    have hv0 : (0 : G) +ᵥ K = K := zero_vadd G K
    rw [hv0, Set.inter_self]
    have hpos : 0 < μ K := by
      have h0int : (0 : G) ∈ interior K := mem_interior_iff_mem_nhds.mpr hK.2.1
      exact (isOpen_interior.measure_pos μ ⟨0, h0int⟩).trans_le (measure_mono interior_subset)
    have hfin : μ K ≠ ⊤ := hK.1.measure_lt_top.ne
    have hreal : 0 < (μ K).toReal := ENNReal.toReal_pos hpos.ne' hfin
    exact Complex.ofReal_ne_zero.mpr hreal.ne'
  · intro x
    rw [indicatorConvolution_eq_measure μ hK x]
    exact ⟨Complex.ofReal_im _, by simp [ENNReal.toReal_nonneg]⟩
  · exact hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hC hsupp)

end OMA.S_mo_101301_Proof

theorem OMA.solution : type_of% @OMA.S_mo_101301.main := by
  intro G _ _ _ _ _ _ _ μ _ _ C hC hC0
  have hexK : ∃ K : Set G, OMA.S_mo_101301.Admissible C K :=
    OMA.S_mo_101301_Proof.exists_admissible hC0
  have hall : ∀ K : Set G, OMA.S_mo_101301.Admissible C K →
      OMA.S_mo_101301.Qualifies μ C (OMA.S_mo_101301.indicatorConvolution μ K) :=
    fun K hK => OMA.S_mo_101301_Proof.qualifies_indicatorConvolution μ hC hK
  rcases hexK with ⟨K, hK⟩
  exact ⟨⟨OMA.S_mo_101301.indicatorConvolution μ K, hall K hK⟩, ⟨K, hK⟩, hall⟩
